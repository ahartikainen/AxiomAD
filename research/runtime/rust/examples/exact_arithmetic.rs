//! Raw-word probe for independent rational regression checks.
use axiomad_v2::exact_arithmetic::*;
use std::io::{self, BufRead};

fn binary(j: BinaryJet) -> Vec<u64> {
    vec![
        j.value,
        j.tangent,
        j.gradient_a,
        j.gradient_b,
        j.hvp_a,
        j.hvp_b,
    ]
}
fn unary(j: UnaryJet) -> Vec<u64> {
    vec![j.value, j.tangent, j.gradient, j.hvp]
}
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.expect("input");
        let mut tokens = line.split_whitespace();
        let op = tokens.next().expect("operation");
        let v: Vec<u64> = tokens.map(|s| s.parse().expect("word")).collect();
        let result = match (op, v.as_slice()) {
            ("add", [a, b]) => exact_add_words(*a, *b).map(|w| vec![w]),
            ("sub", [a, b]) => exact_sub_words(*a, *b).map(|w| vec![w]),
            ("mul", [a, b]) => exact_mul_words(*a, *b).map(|w| vec![w]),
            ("div", [a, b]) => exact_div_words(*a, *b).map(|w| vec![w]),
            ("add", [a, b, da, db]) => exact_add_jet(*a, *b, *da, *db).map(binary),
            ("sub", [a, b, da, db]) => exact_sub_jet(*a, *b, *da, *db).map(binary),
            ("mul", [a, b, da, db]) => exact_mul_jet(*a, *b, *da, *db).map(binary),
            ("div", [a, b, da, db]) => exact_div_jet(*a, *b, *da, *db).map(binary),
            ("square", [a, da]) => exact_square_jet(*a, *da).map(unary),
            ("reciprocal", [a, da]) => exact_reciprocal_jet(*a, *da).map(unary),
            _ => panic!("invalid probe request"),
        };
        match result {
            Some(words) => println!(
                "{}",
                words
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            None => println!("none"),
        }
    }
}
