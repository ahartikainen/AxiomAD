//! Diagnostic CLI; use the library Prepared API for repeated evaluation.
use axiomad_v2::structured::{Policy, Prepared};
use axiomad_v2::EvalResult;
fn vector(s: &str) -> EvalResult<Vec<f64>> {
    if s.is_empty() {
        return Ok(Vec::new());
    }
    s.split(',')
        .map(|x| x.parse().map_err(|_| "invalid numeric input".to_string()))
        .collect()
}
fn run() -> EvalResult<()> {
    let a: Vec<_> = std::env::args().skip(1).collect();
    if a.len() != 9 {
        return Err("usage: axiomad-structured ordered|reassociate program data params inputs direction seed input_direction seed_direction".into());
    }
    let policy = match a[0].as_str() {
        "ordered" => Policy::Ordered,
        "reassociate" => Policy::Reassociate,
        _ => return Err("invalid policy".into()),
    };
    let text = std::fs::read_to_string(&a[1]).map_err(|e| e.to_string())?;
    let v: Vec<_> = a[2..]
        .iter()
        .map(|x| vector(x))
        .collect::<EvalResult<_>>()?;
    let p = Prepared::prepare(&text, &v[0], policy)?;
    let r = p.run(&v[1], &v[2], &v[3], &v[4], &v[5], &v[6])?;
    let s = p.stats();
    println!("{{\"value\":{:?},\"jvp\":{:?},\"gradient\":{:?},\"hvp\":{:?},\"input_gradient\":{:?},\"input_hvp\":{:?},\"stats\":{{\"dense\":{},\"diagonal\":{},\"sparse\":{},\"low_rank\":{},\"kronecker\":{},\"stored_coefficients\":{},\"matvec_terms\":{},\"vector_slots\":{},\"coefficient_nodes\":{},\"mixed_splits\":{},\"banded\":{},\"triangular\":{},\"blocks\":{},\"batched\":{},\"row_runs\":{}}}}}",r.value,r.jvp,r.gradient,r.hvp,r.input_gradient,r.input_hvp,s.dense,s.diagonal,s.sparse,s.low_rank,s.kronecker,s.stored_coefficients,s.matvec_terms,s.vector_slots,s.coefficient_nodes,s.mixed_splits,s.banded,s.triangular,s.blocks,s.batched,s.row_runs);
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
