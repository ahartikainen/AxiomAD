//! Line-oriented raw-word probe for the independent integer oracle.
use axiomad_v2::wide_rounded_arithmetic::*;
use std::io::{self, BufRead};

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let words: Vec<_> = line.split_ascii_whitespace().collect();
        assert_eq!(
            words.len(),
            4,
            "expected operation and three hexadecimal words"
        );
        let a = u64::from_str_radix(words[1], 16).unwrap();
        let b = u64::from_str_radix(words[2], 16).unwrap();
        let c = u64::from_str_radix(words[3], 16).unwrap();
        let result = match words[0] {
            "add" => wide_add_words(a, b),
            "sub" => wide_sub_words(a, b),
            "fma" => wide_fma_words(a, b, c),
            _ => panic!("unknown operation"),
        };
        match result {
            Some(w) => println!("{w:016x}"),
            None => println!("none"),
        }
    }
    Ok(())
}
