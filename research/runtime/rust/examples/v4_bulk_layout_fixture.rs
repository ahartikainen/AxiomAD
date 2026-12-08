//! Export the exact admitted native layouts as independent Lean fixtures.
//! Events are independently enumerated for this particular graph.
use axiomad_v2::v4_bulk::{Input, LayoutEntry, Op, Plan, Shape};
fn emit(name: &str, entries: &[LayoutEntry], cap: usize, access: &[(usize, usize)]) {
    print!("def {name} : List Allocation := [");
    for (i, l) in entries.iter().enumerate() {
        if i > 0 {
            print!(",");
        }
        // Convert inclusive Rust endpoints to half-open reference lifetimes.
        print!(
            "\n  \u{27e8}{},{},{},{}\u{27e9}",
            l.offset,
            l.len,
            l.first,
            l.last + 1
        );
    }
    println!("]\nexample : checkLayout {cap} {name} = true := by decide");
    for &(r, t) in access {
        let i = entries.iter().position(|l| l.register == r).unwrap();
        println!("example : live ({name}[{i}]'(by decide)) {t} := by unfold live; decide");
    }
}
fn main() {
    // f = s*sum((x+x)^2) + sum(x) - s*s. Includes reused and
    // repeated operands, shared accumulation, and a disconnected input.
    let ins = [
        Input {
            shape: Shape::Vector(3),
            active: true,
        },
        Input {
            shape: Shape::Scalar,
            active: true,
        },
        Input {
            shape: Shape::Vector(2),
            active: true,
        },
    ];
    let ops = [
        Op::Add(0, 0),
        Op::Mul(3, 3),
        Op::Sum(4),
        Op::Scale(1, 5),
        Op::Sum(0),
        Op::Add(6, 7),
        Op::Mul(1, 1),
        Op::Sub(8, 9),
        Op::Sum(2),
    ];
    let (plan, c) = Plan::prepare_with_layout(&ins, &ops, 10, true).unwrap();
    let n = 12;
    let mut p = vec![
        (0, 0),
        (1, 1),
        (2, 2),
        (0, 3),
        (3, 4),
        (4, 5),
        (1, 6),
        (5, 6),
        (0, 7),
        (6, 8),
        (7, 8),
        (1, 9),
        (8, 10),
        (9, 10),
        (2, 11),
        (10, n),
    ];
    p.extend((3..12).map(|r| (r, r)));
    p.extend([
        (3, 2 * n - 4),
        (5, 2 * n - 6),
        (1, 2 * n - 6),
        (1, 2 * n - 9),
    ]);
    let mut a = vec![(10, n), (0, 2 * n + 1), (1, 2 * n + 1)];
    for (r, parents) in [
        (10, vec![8, 9]),
        (9, vec![1]),
        (8, vec![6, 7]),
        (7, vec![0]),
        (6, vec![1, 5]),
        (5, vec![4]),
        (4, vec![3]),
        (3, vec![0]),
    ] {
        a.push((r, 2 * n - r));
        a.extend(parents.into_iter().map(|q| (q, 2 * n - r)));
    }
    assert!(c
        .adjoint
        .iter()
        .all(|l| l.register != 2 && l.register != 11));
    println!("import BulkArenaContracts\nopen AxiomADResearch.TypedArenaContracts");
    emit("nativePrimal", &c.primal, plan.stats().primal_slots, &p);
    emit("nativeAdjoint", &c.adjoint, plan.stats().adjoint_slots, &a);
    println!("example : checkLayout 4 [\u{27e8}0,3,0,3\u{27e9},\u{27e8}2,2,2,5\u{27e9}] = false := by decide");
}
