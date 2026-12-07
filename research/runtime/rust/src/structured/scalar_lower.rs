//! Bounded scalar candidate derived from the validated structured plan, not
//! from a dense expansion of its original mathematical matrix. Optional search
//! path only: CSE and accumulation can change floating-point results.
use super::{Instruction, Prepared};
use crate::{Builder, EvalResult, Node, Prepared as Scalar};

impl Prepared {
    pub(super) fn scalar_candidate(&self) -> EvalResult<Scalar> {
        if self.stats.matvec_terms > 200_000
            || self.stats.vector_slots > 200_000
            || self.nodes.len() > 200_000
        {
            return Err("scalar expansion budget".into());
        }
        let mut b = Builder {
            nodes: self.nodes.clone(),
            memo: self
                .nodes
                .iter()
                .copied()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect(),
        };
        let inputs = (0..self.shapes.iter().sum::<usize>())
            .map(|i| b.emit(Node::Input(i)))
            .collect::<EvalResult<Vec<_>>>()?;
        let mut regs = Vec::new();
        let mut off = 0;
        for &n in &self.shapes {
            regs.push(inputs[off..off + n].to_vec());
            off += n;
        }
        for op in &self.ops {
            let y = match op {
                Instruction::Linear(a, l) => {
                    let mut y = Vec::with_capacity(l.output_size()?);
                    for batch in 0..l.outer {
                        for i in 0..l.m {
                            for lane in 0..l.inner {
                                let mut acc = b.constant(0.)?;
                                l.for_row(i, |j, c| {
                                    let ci = c.node(&mut b)?;
                                    let x = regs[*a][(batch * l.n + j) * l.inner + lane];
                                    let z = b.emit(Node::Mul(ci, x))?;
                                    acc = b.emit(Node::Add(acc, z))?;
                                    Ok(())
                                })?;
                                y.push(acc);
                            }
                        }
                    }
                    y
                }
                Instruction::Unary(a, u) => regs[*a]
                    .iter()
                    .map(|&x| b.emit(Node::Unary(*u, x)))
                    .collect::<EvalResult<_>>()?,
                Instruction::Add(a, c) | Instruction::Mul(a, c) => regs[*a]
                    .iter()
                    .zip(&regs[*c])
                    .map(|(&x, &y)| {
                        b.emit(if matches!(op, Instruction::Add(..)) {
                            Node::Add(x, y)
                        } else {
                            Node::Mul(x, y)
                        })
                    })
                    .collect::<EvalResult<_>>()?,
                Instruction::Sum(a) => vec![b.sum(&regs[*a])?],
                Instruction::Gather(a, ix) => ix.iter().map(|&i| regs[*a][i]).collect(),
                Instruction::Scatter(a, ix) => {
                    let z = b.constant(0.)?;
                    let mut y = vec![z; self.widths[regs.len()]];
                    for (&j, &x) in ix.iter().zip(&regs[*a]) {
                        y[j] = b.emit(Node::Add(y[j], x))?;
                    }
                    y
                }
                Instruction::Solve(..) => {
                    return Err("scalar expansion of triangular solve disabled".into())
                }
            };
            regs.push(y);
        }
        Ok(Scalar {
            nodes: b.nodes,
            params: self.params.clone(),
            inputs,
            shapes: self.shapes.clone(),
            outputs: regs[self.output].clone(),
        })
    }
}
