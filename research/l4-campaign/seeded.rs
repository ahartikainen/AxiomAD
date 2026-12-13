//! Staged child of the audited rounded SSA module. Not part of its registered L4 scope.
use super::*;

/// Dense reverse seeds in tape order. `direction` on a seed is its directional
/// change, not an additional input variable. Fixed objective weights use +0.
/// Inactive inputs retain their primal values, have +0 forward direction and
/// +0 exported adjoints. All supplied words, even masked directions, must be
/// finite. Every graph operation still runs, including unseeded branches.
pub fn seeded_ad(
    inputs: &[ActiveWord],
    active: &[bool],
    code: &[Instruction],
    seeds: &[ActiveWord],
) -> Option<RoundedResult> {
    if inputs.len() != active.len() || inputs.len() > MAX_NODES || code.len() > MAX_NODES {
        return None;
    }
    let total = inputs.len() + code.len();
    if total == 0 || total > MAX_NODES || seeds.len() != total {
        return None;
    }
    let mut masked = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        let x = inputs[i];
        if !finite_word(x.value) || !finite_word(x.direction) {
            return None;
        }
        masked.push(ActiveWord {
            value: x.value,
            direction: if active[i] { x.direction } else { 0 },
        });
        i += 1;
    }
    let initial = take!(input_trace(seeds));
    let (trace, edges) = take!(forward(&masked, code));
    let mut adj = take!(reverse(inputs.len(), &edges, initial));
    let zero = constant(0);
    i = 0;
    while i < inputs.len() {
        if !active[i] {
            adj[i] = (zero, zero);
        }
        i += 1;
    }
    Some((trace, adj))
}

/// A row-major A*x plan with inputs [A flattened, x]. No zero-sized axes
/// in this staged scope. Output slots are in row order. The left-to-right
/// product/sum graph uses the existing bounded scalar operations.
#[derive(Debug)]
pub struct MatvecPlan {
    pub inputs: usize,
    pub code: Vec<Instruction>,
    pub outputs: Vec<usize>,
}

pub fn matvec_plan(rows: usize, cols: usize) -> Option<MatvecPlan> {
    if rows == 0 || cols == 0 || rows > MAX_NODES || cols > MAX_NODES {
        return None;
    }
    let cells = take!(rows.checked_mul(cols));
    let inputs = take!(cells.checked_add(cols));
    let per_row = take!(cols.checked_add(cols - 1));
    let ops = take!(rows.checked_mul(per_row));
    let total = take!(inputs.checked_add(ops));
    if total > MAX_NODES {
        return None;
    }
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    let mut r = 0;
    while r < rows {
        let mut c = 0;
        let mut acc = 0;
        while c < cols {
            let product = inputs + code.len();
            code.push(Instruction::Mul(r * cols + c, cells + c));
            if c == 0 {
                acc = product;
            } else {
                let sum = inputs + code.len();
                code.push(Instruction::Add(acc, product));
                acc = sum;
            }
            c += 1;
        }
        outputs.push(acc);
        r += 1;
    }
    Some(MatvecPlan { inputs, code, outputs })
}

/// All these plans operate on one nonempty real vector. Mean and sample SD
/// append exact, inactive integer constants. SD is intentionally rejected by
/// the rounded square-root domain guard when its variance enclosure is not
/// strictly positive; no derivative is claimed at zero variance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduction { Product, CumulativeSum, Mean, SampleSd }

pub struct ReductionPlan {
    data_inputs: usize,
    constants: Vec<ActiveWord>,
    code: Vec<Instruction>,
    outputs: Vec<usize>,
}

// Exact binary64 encoding of a positive bounded integer, without floating
// conversion. The bound also makes all shift counts and bit fields safe.
fn count_word(n: usize) -> Option<u64> {
    if n == 0 || n > MAX_NODES { return None; }
    let mut m = n;
    let mut exponent = 0u32;
    while m > 1 { m /= 2; exponent += 1; }
    let fraction = ((n as u64) << (52 - exponent)) & ((1u64 << 52) - 1);
    Some(((1023 + exponent as u64) << 52) | fraction)
}

fn append(code: &mut Vec<Instruction>, inputs: usize, op: Instruction) -> usize {
    let target = inputs + code.len();
    code.push(op);
    target
}

pub fn reduction_plan(n: usize, kind: Reduction) -> Option<ReductionPlan> {
    if n == 0 || n > MAX_NODES || (kind == Reduction::SampleSd && n < 2) { return None; }
    let extra = match kind { Reduction::Mean => 1, Reduction::SampleSd => 2, _ => 0 };
    let inputs = take!(n.checked_add(extra));
    let ops = match kind {
        Reduction::Mean => n,
        Reduction::SampleSd => take!(take!(n.checked_mul(4)).checked_add(1)),
        _ => n - 1,
    };
    if take!(inputs.checked_add(ops)) > MAX_NODES { return None; }
    let mut constants = Vec::new();
    if extra > 0 { constants.push(ActiveWord { value: take!(count_word(n)), direction: 0 }); }
    if extra == 2 { constants.push(ActiveWord { value: take!(count_word(n-1)), direction: 0 }); }
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    let mut acc = 0;
    if kind == Reduction::CumulativeSum { outputs.push(acc); }
    let mut i = 1;
    while i < n {
        let op = if kind == Reduction::Product { Instruction::Mul(acc,i) } else { Instruction::Add(acc,i) };
        acc = append(&mut code, inputs, op);
        if kind == Reduction::CumulativeSum { outputs.push(acc); }
        i += 1;
    }
    if extra > 0 { acc = append(&mut code,inputs,Instruction::Div(acc,n)); }
    if kind == Reduction::SampleSd {
        let mean = acc;
        let mut ss = 0;
        i = 0;
        while i < n {
            let centered = append(&mut code,inputs,Instruction::Sub(i,mean));
            let square = append(&mut code,inputs,Instruction::Square(centered));
            ss = if i == 0 { square } else { append(&mut code,inputs,Instruction::Add(ss,square)) };
            i += 1;
        }
        let variance = append(&mut code,inputs,Instruction::Div(ss,n+1));
        acc = append(&mut code,inputs,Instruction::Sqrt(variance));
    }
    if kind != Reduction::CumulativeSum { outputs.push(acc); }
    Some(ReductionPlan { data_inputs:n, constants, code, outputs })
}

impl ReductionPlan {
    pub fn tape_len(&self) -> usize { self.data_inputs + self.constants.len() + self.code.len() }
    pub fn outputs(&self) -> &[usize] { &self.outputs }
    pub fn instructions(&self) -> &[Instruction] { &self.code }
    pub fn constants(&self) -> &[ActiveWord] { &self.constants }
    /// User seeds apply to the complete tape, including the inactive constant
    /// positions. Those constant adjoints are always masked on export.
    pub fn evaluate(&self, x: &[ActiveWord], active: &[bool], seeds: &[ActiveWord]) -> Option<RoundedResult> {
        if x.len() != self.data_inputs || active.len() != self.data_inputs { return None; }
        let mut inputs = x.to_vec();
        inputs.extend_from_slice(&self.constants);
        let mut mask = active.to_vec();
        mask.resize(inputs.len(),false);
        seeded_ad(&inputs,&mask,&self.code,seeds)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn word(v: f64, d: f64) -> ActiveWord {
        ActiveWord { value: v.to_bits(), direction: d.to_bits() }
    }
    fn exact(p: BoundedWord, expected: f64) {
        assert_eq!(f64::from_bits(p.estimate()), expected);
        assert!(f64::from_bits(p.lower()) <= expected);
        assert!(expected <= f64::from_bits(p.upper()));
    }
    #[test]
    fn seed_compatibility() {
        let x = [word(2., 3.), word(4., 5.)];
        let code = [Instruction::Mul(0, 1), Instruction::Square(2)];
        let seeds = [word(0.,0.),word(0.,0.),word(0.,0.),word(1.,0.)];
        assert_eq!(seeded_ad(&x, &[true,true], &code, &seeds), rounded_ssa_ad(&x,&code));
    }
    #[test]
    fn seed_multiple_and_directional() {
        // F = 2*x*x + 3*x, x'=4; weight direction (5,7).
        let x = [word(2.,4.)];
        let seeds = [word(3.,7.), word(2.,5.)];
        let (trace, adj) = seeded_ad(&x,&[true], &[Instruction::Square(0)], &seeds).unwrap();
        exact(trace[1].0, 4.); exact(trace[1].1, 16.);
        exact(adj[0].0,11.); exact(adj[0].1,43.);
    }
    #[test]
    fn seed_inactive_and_direct_input() {
        let x = [word(2.,4.),word(3.,9.)];
        let seeds = [word(7.,0.),word(5.,0.),word(1.,0.)];
        let (trace, adj) = seeded_ad(&x,&[true,false], &[Instruction::Mul(0,1)], &seeds).unwrap();
        exact(trace[2].0,6.); exact(trace[2].1,12.);
        exact(adj[0].0,10.); exact(adj[0].1,0.);
        assert_eq!(adj[1],(constant(0),constant(0)));
    }
    #[test]
    fn seed_rejections() {
        let x = [word(1.,2.)]; let seeds = [word(1.,0.)];
        assert!(seeded_ad(&x,&[],&[],&seeds).is_none());
        assert!(seeded_ad(&x,&[true],&[],&[]).is_none());
        assert!(seeded_ad(&[word(1.,f64::NAN)],&[false],&[],&seeds).is_none());
        assert!(seeded_ad(&x,&[true],&[],&[word(f64::INFINITY,0.)]).is_none());
        assert!(seeded_ad(&x,&[true],&[Instruction::Neg(1)],&[word(0.,0.);2]).is_none());
        assert!(seeded_ad(&[word(0.,0.)],&[true],&[Instruction::Reciprocal(0)],&[word(0.,0.);2]).is_none());
        assert!(seeded_ad(&[],&[],&[],&[]).is_none());
    }
    #[test]
    fn seed_matvec_weighted_gradient_hvp() {
        let p = matvec_plan(2,2).unwrap();
        let x = [word(1.,0.),word(2.,0.),word(3.,0.),word(4.,0.),word(5.,1.),word(6.,2.)];
        let mut seeds = vec![word(0.,0.);p.inputs+p.code.len()];
        seeds[p.outputs[0]]=word(2.,0.); seeds[p.outputs[1]]=word(3.,0.);
        let (trace,adj) = seeded_ad(&x,&[true;6],&p.code,&seeds).unwrap();
        exact(trace[p.outputs[0]].0,17.); exact(trace[p.outputs[1]].0,39.);
        exact(trace[p.outputs[0]].1,5.); exact(trace[p.outputs[1]].1,11.);
        for (i,(g,h)) in [(10.,2.),(12.,4.),(15.,3.),(18.,6.),(11.,0.),(16.,0.)].into_iter().enumerate() {
            exact(adj[i].0,g); exact(adj[i].1,h);
        }
    }
    #[test]
    fn seed_matvec_layout() {
        for r in 1..8 { for c in 1..8 {
            let p = matvec_plan(r,c).unwrap();
            assert_eq!(p.inputs,r*c+c);
            assert_eq!(p.code.len(),r*(2*c-1));
            for (i,op) in p.code.iter().enumerate() {
                match *op { Instruction::Mul(a,b)|Instruction::Add(a,b) => assert!(a<p.inputs+i && b<p.inputs+i), _=>panic!() }
            }
            for (i,&out) in p.outputs.iter().enumerate() { assert_eq!(out,p.inputs+(i+1)*(2*c-1)-1); }
        }}
        assert!(matvec_plan(0,2).is_none()); assert!(matvec_plan(2,0).is_none());
        assert!(matvec_plan(usize::MAX,2).is_none()); assert!(matvec_plan(MAX_NODES,2).is_none());
    }
    #[test]
    fn reduction_product_and_cumsum() {
        let x = [word(2.,1.),word(3.,2.),word(4.,3.)];
        let p = reduction_plan(3,Reduction::Product).unwrap();
        let mut seeds = vec![word(0.,0.);3+p.code.len()];
        seeds[p.outputs[0]]=word(1.,0.);
        let (trace,adj) = p.evaluate(&x,&[true;3],&seeds).unwrap();
        exact(trace[p.outputs[0]].0,24.); exact(trace[p.outputs[0]].1,46.);
        for (i,(g,h)) in [(12.,17.),(8.,10.),(6.,7.)].into_iter().enumerate() {
            exact(adj[i].0,g); exact(adj[i].1,h);
        }
        let p = reduction_plan(3,Reduction::CumulativeSum).unwrap();
        let mut seeds = vec![word(0.,0.);3+p.code.len()];
        for (i,&j) in p.outputs.iter().enumerate() { seeds[j]=word((i+1) as f64,0.); }
        let (trace,adj)=p.evaluate(&x,&[true;3],&seeds).unwrap();
        for (i,(v,g)) in [(2.,6.),(5.,5.),(9.,3.)].into_iter().enumerate() {
            exact(trace[p.outputs[i]].0,v); exact(adj[i].0,g); exact(adj[i].1,0.);
        }
    }
    #[test]
    fn reduction_mean_sd() {
        let p = reduction_plan(2,Reduction::Mean).unwrap();
        let mut seeds = vec![word(0.,0.);3+p.code.len()];
        seeds[p.outputs[0]]=word(1.,0.);
        let (trace,adj)=p.evaluate(&[word(2.,1.),word(4.,3.)],&[true;2],&seeds).unwrap();
        exact(trace[p.outputs[0]].0,3.); exact(trace[p.outputs[0]].1,2.);
        exact(adj[0].0,0.5); exact(adj[1].0,0.5); exact(adj[2].0,0.);
        let p = reduction_plan(5,Reduction::SampleSd).unwrap();
        let x = [-2.,-2.,0.,2.,2.].map(|v|word(v,v));
        let mut seeds=vec![word(0.,0.);7+p.code.len()]; seeds[p.outputs[0]]=word(1.,0.);
        let (trace,adj)=p.evaluate(&x,&[true;5],&seeds).unwrap();
        exact(trace[p.outputs[0]].0,2.); exact(trace[p.outputs[0]].1,2.);
        for (i,g) in [-0.25,-0.25,0.,0.25,0.25].into_iter().enumerate() {
            exact(adj[i].0,g); exact(adj[i].1,0.);
        }
        assert!(p.evaluate(&[word(1.,0.);5],&[true;5],&seeds).is_none());
    }
    #[test]
    fn reduction_counts_and_layout() {
        for n in 1..=MAX_NODES { assert_eq!(count_word(n),Some((n as f64).to_bits())); }
        assert!(count_word(0).is_none()); assert!(count_word(MAX_NODES+1).is_none());
        for n in 1..30 { for kind in [Reduction::Product,Reduction::CumulativeSum,Reduction::Mean,Reduction::SampleSd] {
            if n==1 && kind==Reduction::SampleSd { assert!(reduction_plan(n,kind).is_none()); continue; }
            let p=reduction_plan(n,kind).unwrap(); let inputs=n+p.constants.len();
            let expected=match kind { Reduction::Mean=>n,Reduction::SampleSd=>4*n+1,_=>n-1 };
            assert_eq!(p.code.len(),expected);
            for (i,op) in p.code.iter().enumerate() { match *op {
                Instruction::Add(a,b)|Instruction::Sub(a,b)|Instruction::Mul(a,b)|Instruction::Div(a,b)=>assert!(a<inputs+i && b<inputs+i),
                Instruction::Square(a)|Instruction::Sqrt(a)=>assert!(a<inputs+i),_=>panic!()
            }}
            assert!(p.outputs.iter().all(|&i|i<inputs+p.code.len()));
        }}
        assert!(reduction_plan(0,Reduction::Mean).is_none());
        assert!(reduction_plan(MAX_NODES,Reduction::Mean).is_none());
        assert!(reduction_plan(usize::MAX,Reduction::Product).is_none());
    }

}
