use axiomad_v2::v4::{validate_layout, Input, Op, Plan, Ty, Value};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
};

// Count allocations on only this test thread; other concurrently running tests
// cannot perturb the result. Instrumentation is test-only.
struct Counting;
thread_local! {
    static TRACK: Cell<bool> = const { Cell::new(false) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}
fn count() {
    let _ = TRACK.try_with(|t| {
        if t.get() {
            let _ = CALLS.try_with(|c| c.set(c.get() + 1));
        }
    });
}
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        count();
        unsafe { System.realloc(p, l, n) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static ALLOC: Counting = Counting;
const X: Input = Input {
    ty: Ty::Real,
    active: true,
};
fn fixed(ty: Ty) -> Input {
    Input { ty, active: false }
}
fn r(x: f64) -> Value {
    Value::Real(x)
}

#[test]
fn mixed_types_aliases_and_branch_derivatives() {
    // f = x^2 + x*(count + 1) if categories agree, otherwise -x.
    let ins = [
        X,
        fixed(Ty::Integer),
        fixed(Ty::Category(3)),
        fixed(Ty::Category(3)),
    ];
    let ops = [
        Op::Literal(Ty::Integer, Value::Integer(1)), // 4
        Op::IntAdd(1, 4),
        Op::IntReal(5),
        Op::CatEq(2, 3), // 5,6,7
        Op::Mul(0, 0),
        Op::Mul(0, 6),
        Op::Add(8, 9), // 8,9,10
        Op::Neg(0),
        Op::Select(7, 10, 11),
        Op::Copy(12), // 11,12,13
    ];
    let p = Plan::prepare(&ins, &ops, 13, true).unwrap();
    assert!(p
        .layout()
        .iter()
        .filter(|l| l.ty != Ty::Real)
        .all(|l| l.adjoint.is_none()));
    let mut w = p.workspace();
    for (a, b) in [(0, 0), (0, 1), (2, 2), (2, 1)] {
        let values = [
            r(2.),
            Value::Integer(4),
            Value::Category(a),
            Value::Category(b),
        ];
        let (v, g) = w.gradient(&values).unwrap();
        if a == b {
            assert_eq!((v, g), (14., &[9.][..]));
        } else {
            assert_eq!((v, g), (-2., &[-1.][..]));
        }
    }
    // Selection of discrete values and boolean negation.
    let ins = [
        X,
        fixed(Ty::Boolean),
        fixed(Ty::Integer),
        fixed(Ty::Integer),
    ];
    let ops = [
        Op::Not(1),
        Op::Select(4, 2, 3),
        Op::IntReal(5),
        Op::Mul(0, 6),
    ];
    let p = Plan::prepare(&ins, &ops, 7, true).unwrap();
    let mut w = p.workspace();
    assert_eq!(
        w.gradient(&[
            r(2.),
            Value::Boolean(true),
            Value::Integer(3),
            Value::Integer(5)
        ])
        .unwrap(),
        (10., &[5.][..])
    );
}

#[test]
fn admission_and_runtime_rejection_recovery() {
    assert!(Plan::prepare(&[X], &[Op::Add(0, 1)], 1, true).is_err());
    assert!(Plan::prepare(&[X], &[Op::Literal(Ty::Real, r(f64::NAN))], 1, true).is_err());
    assert!(Plan::prepare(
        &[Input {
            ty: Ty::Integer,
            active: true
        }],
        &[],
        0,
        true
    )
    .is_err());
    assert!(Plan::prepare(&[X, fixed(Ty::Integer)], &[Op::Add(0, 1)], 2, true).is_err());
    assert!(Plan::prepare(&[X, fixed(Ty::Category(0))], &[], 0, true).is_err());
    assert!(Plan::prepare(
        &[X, fixed(Ty::Category(2)), fixed(Ty::Category(3))],
        &[Op::CatEq(1, 2)],
        0,
        true
    )
    .is_err());
    assert!(Plan::prepare(
        &[X, fixed(Ty::Boolean), fixed(Ty::Integer)],
        &[Op::Select(1, 0, 2)],
        3,
        true
    )
    .is_err());
    let p = Plan::prepare(
        &[X, fixed(Ty::Integer), fixed(Ty::Category(2))],
        &[Op::IntAdd(1, 1), Op::IntReal(3), Op::Mul(0, 4)],
        5,
        true,
    )
    .unwrap();
    let mut w = p.workspace();
    assert!(w
        .gradient(&[r(1.), Value::Integer(i64::MAX), Value::Category(1)])
        .is_err());
    assert!(w
        .gradient(&[r(1.), Value::Integer(2), Value::Category(2)])
        .is_err());
    assert!(w
        .gradient(&[r(f64::MAX), Value::Integer(2), Value::Category(0)])
        .is_err());
    assert!(w
        .gradient(&[r(f64::NAN), Value::Integer(2), Value::Category(0)])
        .is_err());
    assert!(w.gradient(&[r(2.), r(2.), Value::Category(0)]).is_err());
    assert!(w.gradient(&[]).is_err());
    assert_eq!(
        w.gradient(&[r(3.), Value::Integer(2), Value::Category(0)])
            .unwrap(),
        (12., &[4.][..])
    );
    // Finite primal with overflowing reverse contribution, then recovery.
    let p = Plan::prepare(&[X, X], &[Op::Mul(0, 1), Op::Add(2, 2)], 3, true).unwrap();
    let mut w = p.workspace();
    assert!(w.gradient(&[r(0.), r(f64::MAX)]).is_err());
    assert_eq!(w.gradient(&[r(2.), r(3.)]).unwrap(), (12., &[6., 4.][..]));
}

#[test]
fn planner_validator_and_no_allocations() {
    let mut ops = vec![Op::Literal(Ty::Real, r(1.))];
    for i in 0..2000 {
        ops.push(Op::Add(i + 1, 0));
    }
    let p = Plan::prepare(&[X], &ops, 2001, true).unwrap();
    let full = Plan::prepare(&[X], &ops, 2001, false).unwrap();
    assert!(p.stats().capacities[0] <= 3);
    assert_eq!(full.stats().capacities[0], 2002);
    validate_layout(p.layout(), p.stats().capacities).unwrap();
    let mut wrong = p.layout().to_vec();
    wrong[1].offset = wrong[0].offset;
    assert!(validate_layout(&wrong, p.stats().capacities).is_err());
    wrong = p.layout().to_vec();
    wrong[0].offset = p.stats().capacities[0];
    assert!(validate_layout(&wrong, p.stats().capacities).is_err());
    let mut w = p.workspace();
    let mut other = p.workspace();
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    let mut correct = true;
    for _ in 0..20 {
        correct &= w
            .gradient(&[r(2.)])
            .is_ok_and(|(v, g)| v == 4001. && g == [2000.]);
        correct &= other
            .gradient(&[r(3.)])
            .is_ok_and(|(v, g)| v == 6001. && g == [2000.]);
        correct &= w.gradient(&[r(f64::NAN)]).is_err();
    }
    TRACK.with(|t| t.set(false));
    assert!(correct);
    assert_eq!(CALLS.with(Cell::get), 0);
}

#[test]
fn output_input_and_constant() {
    let p = Plan::prepare(&[X, X], &[Op::Mul(0, 1)], 0, true).unwrap();
    assert_eq!(
        p.workspace().gradient(&[r(2.), r(3.)]).unwrap(),
        (2., &[1., 0.][..])
    );
    let p = Plan::prepare(
        &[X, fixed(Ty::Real)],
        &[Op::Literal(Ty::Real, r(5.))],
        2,
        true,
    )
    .unwrap();
    assert_eq!(
        p.workspace().gradient(&[r(2.), r(3.)]).unwrap(),
        (5., &[0.][..])
    );
    let p = Plan::prepare(&[], &[Op::Literal(Ty::Real, r(5.))], 0, true).unwrap();
    assert_eq!(p.workspace().gradient(&[]).unwrap(), (5., &[][..]));
}

// Independent, full-register forward-mode interpreter; each input has a
// separate directional derivative. No reuse and no reverse accumulation.
fn forward(ops: &[Op], inputs: [f64; 3], branch: bool) -> (f64, [f64; 3]) {
    let mut v = vec![
        (inputs[0], [1., 0., 0.]),
        (inputs[1], [0., 1., 0.]),
        (inputs[2], [0., 0., 1.]),
        (0., [0.; 3]),
    ];
    for &op in ops {
        let z = match op {
            Op::Literal(Ty::Real, Value::Real(x)) => (x, [0.; 3]),
            Op::Copy(a) => v[a],
            Op::Add(a, b) => (
                v[a].0 + v[b].0,
                std::array::from_fn(|j| v[a].1[j] + v[b].1[j]),
            ),
            Op::Mul(a, b) => (
                v[a].0 * v[b].0,
                std::array::from_fn(|j| v[a].1[j] * v[b].0 + v[a].0 * v[b].1[j]),
            ),
            Op::Neg(a) => (-v[a].0, v[a].1.map(|x| -x)),
            Op::Select(3, a, b) => v[if branch { a } else { b }],
            _ => unreachable!(),
        };
        v.push(z);
    }
    *v.last().unwrap()
}
#[test]
fn randomized_forward_reverse_and_reuse_correspondence() {
    let mut state = 0x1870a1c_u64;
    let mut rnd = || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 32) as usize
    };
    for _ in 0..160 {
        let mut ops = Vec::new();
        for i in 0..90 {
            let pick = |x: usize| {
                let a = x % (3 + i);
                if a >= 3 {
                    a + 1
                } else {
                    a
                }
            };
            let a = pick(rnd());
            let b = pick(rnd());
            ops.push(match rnd() % 6 {
                0 => Op::Add(a, b),
                1 => Op::Mul(a, b),
                2 => Op::Neg(a),
                3 => Op::Copy(a),
                4 => Op::Select(3, a, b),
                _ => Op::Literal(Ty::Real, r(0.25)),
            });
        }
        let ins = [X, X, X, fixed(Ty::Boolean)];
        let packed = Plan::prepare(&ins, &ops, 93, true).unwrap();
        let full = Plan::prepare(&ins, &ops, 93, false).unwrap();
        let mut wp = packed.workspace();
        let mut wf = full.workspace();
        for branch in [false, true] {
            let x = [0.1, -0.2, 0.3];
            let inputs = [r(x[0]), r(x[1]), r(x[2]), Value::Boolean(branch)];
            let (a, g) = wp.gradient(&inputs).unwrap();
            let (b, h) = wf.gradient(&inputs).unwrap();
            assert_eq!(a.to_bits(), b.to_bits());
            assert!(g.iter().zip(h).all(|(x, y)| x.to_bits() == y.to_bits()));
            let (v, d) = forward(&ops, x, branch);
            assert_eq!(a.to_bits(), v.to_bits());
            assert!(g
                .iter()
                .zip(d)
                .all(|(x, y)| (x - y).abs() <= 1e-10 * (1. + y.abs())));
        }
    }
}

#[test]
fn signed_zero_and_lossy_integer_cast() {
    let p = Plan::prepare(&[X], &[Op::Neg(0)], 1, true).unwrap();
    let mut w = p.workspace();
    let (a, g) = w.gradient(&[r(0.)]).unwrap();
    assert_eq!(a.to_bits(), (-0.0f64).to_bits());
    assert_eq!(g, &[-1.]);
    let (b, g) = w.gradient(&[r(-0.)]).unwrap();
    assert_eq!(b.to_bits(), 0.0f64.to_bits());
    assert_eq!(g, &[-1.]);
    let p = Plan::prepare(
        &[X, fixed(Ty::Integer)],
        &[Op::IntReal(1), Op::Mul(0, 2)],
        3,
        true,
    )
    .unwrap();
    let mut w = p.workspace();
    let (v, g) = w.gradient(&[r(1.), Value::Integer(i64::MAX)]).unwrap();
    // Round-to-nearest conversion, deliberately not exact integer semantics.
    assert_eq!(v, 9223372036854775808.0);
    assert_eq!(g, &[v]);
}

#[test]
fn independent_workspaces_on_parallel_threads() {
    let p = Plan::prepare(&[X], &[Op::Mul(0, 0), Op::Add(1, 0)], 2, true).unwrap();
    std::thread::scope(|s| {
        let p = &p;
        for k in 1..=4 {
            s.spawn(move || {
                let mut w = p.workspace();
                let x = k as f64;
                for _ in 0..100 {
                    let (v, g) = w.gradient(&[r(x)]).unwrap();
                    assert_eq!((v, g), (x * x + x, &[2. * x + 1.][..]));
                }
            });
        }
    });
}
