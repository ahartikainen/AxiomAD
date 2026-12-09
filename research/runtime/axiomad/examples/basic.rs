use axiomad::prelude::*;

fn main() -> axiomad::Result<()> {
    let mut graph = Graph::new();
    let x = graph.variable(Shape::Scalar)?;
    let y = graph.variable(Shape::Scalar)?;
    let xx = graph.square(x)?;
    let ey = graph.exp(y)?;
    let sum = graph.add(xx, ey)?;
    let output = graph.log(sum)?;
    let plan = graph.compile(output)?;
    let mut workspace = plan.workspace()?;
    println!("{:?}", workspace.value_and_grad(&[2., 3.])?);
    println!("{:?}", workspace.jvp(&[2., 3.], &[1., 0.])?);
    println!("{:?}", workspace.hvp(&[2., 3.], &[1., 0.])?);
    Ok(())
}
