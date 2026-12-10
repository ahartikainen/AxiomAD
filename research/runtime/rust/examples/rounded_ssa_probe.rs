//! Line-oriented raw-word oracle probe. Inputs and outputs are not converted
//! through decimal or hardware floating-point arithmetic.
use axiomad_v2::exact_matvec::ActiveWord;
use axiomad_v2::exact_ssa_extended::Instruction;
use axiomad_v2::rounded_ssa::rounded_ssa_ad;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.expect("read probe request");
        let mut words = line.split_whitespace();
        let n: usize = words.next().unwrap().parse().unwrap();
        let m: usize = words.next().unwrap().parse().unwrap();
        let input: Vec<_> = (0..n)
            .map(|_| ActiveWord {
                value: u64::from_str_radix(words.next().unwrap(), 16).unwrap(),
                direction: u64::from_str_radix(words.next().unwrap(), 16).unwrap(),
            })
            .collect();
        let code: Vec<_> = (0..m)
            .map(|_| {
                let op = words.next().unwrap();
                let a = words.next().unwrap().parse().unwrap();
                let b = words.next().unwrap().parse().unwrap();
                let c = words.next().unwrap().parse().unwrap();
                use Instruction::*;
                match op {
                    "add" => Add(a, b),
                    "sub" => Sub(a, b),
                    "mul" => Mul(a, b),
                    "neg" => Neg(a),
                    "square" => Square(a),
                    "reciprocal" => Reciprocal(a),
                    "div" => Div(a, b),
                    "fma" => Fma(a, b, c),
                    "sqrt" => Sqrt(a),
                    _ => panic!("unknown probe operation"),
                }
            })
            .collect();
        assert!(words.next().is_none());
        if let Some((trace, adj)) = rounded_ssa_ad(&input, &code) {
            let mut out = String::from("OK");
            for (a, b) in trace.into_iter().chain(adj) {
                for r in [a, b] {
                    use std::fmt::Write;
                    write!(
                        &mut out,
                        " {:016x} {:016x} {:016x}",
                        r.estimate(),
                        r.lower(),
                        r.upper()
                    )
                    .unwrap();
                }
            }
            println!("{out}");
        } else {
            println!("NONE");
        }
    }
}
