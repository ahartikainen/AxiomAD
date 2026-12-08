//! Generate a small Lean fixture from the actual native allocator. The Lean
//! checker is independent of the heap/free-list allocation implementation.
use axiomad_v2::v4::{Input, Op, Plan, Ty, Value};

fn arena(t: Ty) -> usize {
    match t {
        Ty::Real => 0,
        Ty::Integer => 1,
        Ty::Boolean => 2,
        Ty::Category(_) => 3,
    }
}
fn main() {
    let inputs = [
        Input {
            ty: Ty::Real,
            active: true,
        },
        Input {
            ty: Ty::Integer,
            active: false,
        },
        Input {
            ty: Ty::Category(3),
            active: false,
        },
        Input {
            ty: Ty::Category(3),
            active: false,
        },
    ];
    let ops = [
        Op::Literal(Ty::Integer, Value::Integer(1)),
        Op::IntAdd(1, 4),
        Op::IntReal(5),
        Op::CatEq(2, 3),
        Op::Mul(0, 0),
        Op::Mul(0, 6),
        Op::Add(8, 9),
        Op::Neg(0),
        Op::Select(7, 10, 11),
        Op::Copy(12),
    ];
    let p = Plan::prepare(&inputs, &ops, 13, true).unwrap();
    let capacities = p.stats().capacities;
    println!("import ChronologicalArena\nopen AxiomADResearch.ChronologicalArena\n");
    println!("def nativeCapacity (a : Nat) : Nat := match a with\n  | 0 => {}\n  | 1 => {}\n  | 2 => {}\n  | 3 => {}\n  | _ => 0",capacities[0],capacities[1],capacities[2],capacities[3]);
    print!("def nativeLayout : List Cell := [");
    for (i, l) in p.layout().iter().enumerate() {
        if i > 0 {
            print!(",");
        }
        print!(
            "\n  \u{27e8}{},{},{},{}\u{27e9}",
            arena(l.ty),
            l.offset,
            l.first,
            l.last
        );
    }
    println!("]\nexample : check nativeCapacity (fun _ => none) nativeLayout = true := by decide");
    // Independently enumerate the logical forward reads, output read and
    // actual reverse primal reads of this fixed graph. 2*n-r is the reverse
    // event for register r; addition/negation/copy need no reverse primals.
    let events = [
        (1, 5),
        (4, 5),
        (5, 6),
        (2, 7),
        (3, 7),
        (0, 8),
        (0, 9),
        (6, 9),
        (8, 10),
        (9, 10),
        (0, 11),
        (7, 12),
        (10, 12),
        (11, 12),
        (12, 13),
        (13, 14),
        (7, 16),
        (6, 19),
        (0, 20),
    ];
    for (r, t) in events {
        println!(
            "example : live (nativeLayout[{}]'(by decide)) {} := by decide",
            r, t
        );
    }
    // Reverse reads need not remain live through the last event if they have
    // no later consumers. Deliberately move a required read past its lifetime.
    println!("example : \u{ac} live (nativeLayout[7]'(by decide)) 17 := by decide");
    println!("example : check (fun _ => 1) (fun _ => none) [\u{27e8}0,0,0,2\u{27e9},\u{27e8}0,0,2,3\u{27e9}] = false := by decide");
}
