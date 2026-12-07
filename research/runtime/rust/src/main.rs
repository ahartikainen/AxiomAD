//! Small differential-test CLI. The library interface is preferred for reuse.
use axiomad_v2::{EvalResult, Prepared};

fn vector(s:&str)->EvalResult<Vec<f64>> {
    if s.is_empty() { return Ok(Vec::new()); }
    s.split(',').map(|x| x.parse().map_err(|_|"invalid numeric input".to_string())).collect()
}
fn run()->EvalResult<()> {
    let a:Vec<_>=std::env::args().skip(1).collect();
    if a.len()!=8 { return Err("usage: axiomad-v2 program data params inputs direction seed input_direction seed_direction (vectors comma-separated)".into()); }
    let text=std::fs::read_to_string(&a[0]).map_err(|e|e.to_string())?;
    let v:Vec<_>=a[1..].iter().map(|x|vector(x)).collect::<EvalResult<_>>()?;
    let p=Prepared::prepare(&text,&v[0])?;
    let r=p.run(&v[1],&v[2],&v[3],&v[4],&v[5],&v[6])?;
    println!("{{\"value\":{:?},\"jvp\":{:?},\"gradient\":{:?},\"hvp\":{:?},\"input_gradient\":{:?},\"input_hvp\":{:?}}}",r.value,r.jvp,r.gradient,r.hvp,r.input_gradient,r.input_hvp);
    Ok(())
}
fn main() {
    if let Err(e)=run() { eprintln!("{e}"); std::process::exit(1); }
}
