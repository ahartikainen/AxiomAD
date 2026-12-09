use axiomad::prelude::*;

fn main() -> axiomad::Result<()> {
    let mut graph = Graph::new();
    let x = graph.variable(Shape::Vector(3))?;
    let y = graph.mul(x, x)?;
    let sum = graph.sum(y)?;
    let options = CompileOptions::bulk(ExecutionPolicy::IntegerChecked);
    let input = [1., 2., 3.];
    let p = graph.compile_with(y, options)?;
    let mut w = p.workspace()?;
    println!("value: {:?}", w.value(&input)?);
    println!("JVP: {:?}", w.jvp(&input, &[1., 1., 1.])?);
    println!("VJP: {:?}", w.vjp(&input, &[1., 2., 3.])?);
    println!("Jacobian: {:?}", w.jacobian(&input)?);
    let p = graph.compile_with(sum, options)?;
    println!("Hessian: {:?}", p.workspace()?.hessian(&input)?);
    Ok(())
}
