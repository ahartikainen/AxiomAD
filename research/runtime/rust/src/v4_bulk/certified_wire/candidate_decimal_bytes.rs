
#![allow(dead_code)]
pub fn canonical_decimal_bytes(s: &[u8]) -> bool {
    if s.is_empty() || (s.len() > 1 && s[0] == 48) { return false; }
    let mut i = 0;
    while i < s.len() {
        if s[i] < 48 || s[i] > 57 { return false; }
        i += 1;
    }
    true
}

pub fn decode_decimal_u64(s: &[u8]) -> Option<u64> {
    if !canonical_decimal_bytes(s) { return None; }
    let mut i = 0;
    let mut value = 0u64;
    while i < s.len() {
        let digit = (s[i] - 48) as u64;
        if value > (u64::MAX - digit) / 10 { return None; }
        value = value * 10 + digit;
        i += 1;
    }
    Some(value)
}
