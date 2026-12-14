//! Staged child of the audited rounded SSA module. Not part of its registered L4 scope.
use super::*;

#[path = "seed_policy.rs"]
mod seed_policy;
#[path = "layout_policy.rs"]
mod layout_policy;
pub use seed_policy::Reduction;
const _: () = assert!(seed_policy::LIMIT == MAX_NODES);
const _: () = assert!(layout_policy::LIMIT == MAX_NODES);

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
    take!(seed_policy::tape_len(inputs.len(), active.len(), code.len(), seeds.len()));
    let masked = take!(mask_inputs(inputs, active));
    let initial = take!(input_trace(seeds));
    let (trace, edges) = take!(forward(&masked, code));
    let adj = take!(reverse(inputs.len(), &edges, initial));
    let zero = constant(0);
    Some((trace, take!(project_inactive(active, adj, (zero, zero)))))
}

// Closed input-mask loop; also safe when called independently of seeded_ad.
fn mask_inputs(inputs: &[ActiveWord], active: &[bool]) -> Option<Vec<ActiveWord>> {
    if inputs.len() != active.len() || inputs.len() > MAX_NODES { return None; }
    let mut masked = Vec::new();
    let mut i = 0;
    while i < inputs.len() {
        let x = inputs[i];
        let direction = take!(seed_policy::mask_direction(x.value, x.direction, active[i]));
        masked.push(ActiveWord { value: x.value, direction });
        i += 1;
    }
    Some(masked)
}

// Generic projection avoids coupling the memory/frame proof to arithmetic.
// A malformed prefix never produces a partial result.
fn project_inactive<T: Copy>(active: &[bool], mut values: Vec<T>, zero: T) -> Option<Vec<T>> {
    if active.len() > values.len() || values.len() > MAX_NODES { return None; }
    let mut i = 0;
    while i < active.len() {
        if !active[i] {
            values[i] = zero;
        }
        i += 1;
    }
    Some(values)
}

/// Shared row-major matrix product plan. Inputs are left cells followed by
/// right cells, both row major. Outputs are also row major. Matvec uses cols=1.
#[derive(Debug)]
pub struct MatvecPlan {
    pub inputs: usize,
    pub code: Vec<Instruction>,
    pub outputs: Vec<usize>,
}

pub type MatmulPlan = MatvecPlan;

pub fn matmul_plan(rows: usize, inner: usize, cols: usize) -> Option<MatmulPlan> {
    let (left, right, inputs, _, _) = take!(seed_policy::matmul_extent(rows, inner, cols));
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    let mut r = 0;
    while r < rows {
        let mut c = 0;
        while c < cols {
            let mut k = 0;
            let mut acc = 0;
            while k < inner {
                let a = take!(layout_policy::row_major(r, inner, k, left));
                let rel = take!(layout_policy::row_major(k, cols, c, right));
                let b = take!(layout_policy::offset_index(left, rel, inputs));
                let product = take!(append(&mut code, inputs, Instruction::Mul(a, b)));
                acc = if k == 0 { product } else { take!(append(&mut code, inputs, Instruction::Add(acc, product))) };
                k += 1;
            }
            outputs.push(acc);
            c += 1;
        }
        r += 1;
    }
    Some(MatmulPlan { inputs, code, outputs })
}

pub fn matvec_plan(rows: usize, cols: usize) -> Option<MatvecPlan> {
    matmul_plan(rows, cols, 1)
}

pub fn dot_plan(n: usize) -> Option<MatmulPlan> {
    matmul_plan(1, n, 1)
}

/// These plans operate on one nonempty real vector. Mean and sample SD
/// append exact, inactive integer constants. SD is intentionally rejected by
/// the rounded square-root domain guard when its variance enclosure is not
/// strictly positive; no derivative is claimed at zero variance.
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

fn append(code: &mut Vec<Instruction>, inputs: usize, op: Instruction) -> Option<usize> {
    let (a,b) = match op {
        Instruction::Add(a,b) | Instruction::Sub(a,b) | Instruction::Mul(a,b) |
        Instruction::Div(a,b) => (a,b),
        Instruction::Square(a) | Instruction::Sqrt(a) => (a,a),
        _ => return None,
    };
    let target = take!(layout_policy::step_target(inputs, code.len(), a, b));
    code.push(op);
    Some(target)
}

// The complete prefix emitter for all five reduction plans. Each position
// is computed from its loop index, under a single checked extent.
fn reduction_prefix(n: usize, inputs: usize, product: bool, cumulative: bool) -> Option<(Vec<Instruction>, Vec<usize>, usize)> {
    if n == 0 || n > inputs || inputs > MAX_NODES { return None; }
    if n - 1 > MAX_NODES - inputs { return None; }
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    let mut acc = 0;
    if cumulative { outputs.push(acc); }
    let mut i = 1;
    while i < n {
        let op = if product { Instruction::Mul(acc,i) } else { Instruction::Add(acc,i) };
        code.push(op);
        acc = inputs + i - 1;
        if cumulative { outputs.push(acc); }
        i += 1;
    }
    Some((code, outputs, acc))
}

pub fn reduction_plan(n: usize, kind: Reduction) -> Option<ReductionPlan> {
    let (inputs, _, _) = take!(seed_policy::reduction_extent(n, kind));
    let extra = inputs - n;
    let mut constants = Vec::new();
    if extra > 0 { constants.push(ActiveWord { value: take!(count_word(n)), direction: 0 }); }
    if extra == 2 { constants.push(ActiveWord { value: take!(count_word(n-1)), direction: 0 }); }
    let (mut code, mut outputs, mut acc) = take!(reduction_prefix(n, inputs,
        kind == Reduction::Product, kind == Reduction::CumulativeSum));
    if extra > 0 { acc = take!(append(&mut code,inputs,Instruction::Div(acc,n))); }
    if kind == Reduction::SampleSd {
        let mean = acc;
        let mut ss = 0;
        let mut i = 0;
        while i < n {
            let centered = take!(append(&mut code,inputs,Instruction::Sub(i,mean)));
            let square = take!(append(&mut code,inputs,Instruction::Square(centered)));
            ss = if i == 0 { square } else { take!(append(&mut code,inputs,Instruction::Add(ss,square))) };
            i += 1;
        }
        let variance = take!(append(&mut code,inputs,Instruction::Div(ss,n+1)));
        acc = take!(append(&mut code,inputs,Instruction::Sqrt(variance)));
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

/// Evaluate the unique minimum/maximum at the supplied point. Equal extrema
/// (including opposite signed zeros) are rejected: no arbitrary derivative at
/// a nondifferentiable tie is exposed. Nonwinning ties are allowed. The
/// selected index is recomputed for every evaluation, never cached in a plan.
pub fn extrema_ad(inputs: &[ActiveWord], active: &[bool], maximum: bool, weight: ActiveWord)
    -> Option<(usize, RoundedResult)> {
    if inputs.is_empty() || inputs.len() > MAX_NODES || active.len() != inputs.len() { return None; }
    let mut best = 0;
    let mut best_key = 0;
    let mut tied = false;
    let mut i = 0;
    while i < inputs.len() {
        let x = inputs[i];
        if !seed_policy::finite(x.value) || !seed_policy::finite(x.direction) { return None; }
        let word = if x.value & !SIGN == 0 { 0 } else { x.value };
        let key = order_key(word);
        if i == 0 || (if maximum { key > best_key } else { key < best_key }) {
            best = i;
            best_key = key;
            tied = false;
        } else if key == best_key {
            tied = true;
        }
        i += 1;
    }
    if tied { return None; }
    let mut seeds = vec![ActiveWord { value: 0, direction: 0 }; inputs.len()];
    seeds[best] = weight;
    Some((best, take!(seeded_ad(inputs, active, &[], &seeds))))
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
        for n in 1..30 { for kind in [Reduction::Sum,Reduction::Product,Reduction::CumulativeSum,Reduction::Mean,Reduction::SampleSd] {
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

    #[test]
    fn checked_layout_boundaries() {
        use layout_policy::*;
        for rows in 1..8 { for cols in 1..8 {
            for r in 0..=rows { for c in 0..=cols {
                let expected = if r < rows && c < cols { Some(r*cols+c) } else { None };
                assert_eq!(row_major(r,cols,c,rows*cols),expected);
            }}
        }}
        assert_eq!(row_major(usize::MAX,usize::MAX,0,LIMIT),None);
        assert_eq!(row_major(0,0,0,LIMIT),None);
        assert_eq!(row_major(0,1,0,LIMIT+1),None);
        assert_eq!(offset_index(usize::MAX,1,LIMIT),None);
        assert_eq!(offset_index(LIMIT-1,0,LIMIT),Some(LIMIT-1));
        assert_eq!(offset_index(LIMIT-1,1,LIMIT),None);
        assert_eq!(step_target(1,0,0,0),Some(1));
        assert_eq!(step_target(1,0,1,0),None);
        assert_eq!(step_target(1,0,0,1),None);
        assert_eq!(step_target(LIMIT,0,0,0),None);
        assert_eq!(step_target(usize::MAX,1,0,0),None);
        let mut code = Vec::new();
        assert_eq!(append(&mut code,1,Instruction::Add(0,1)),None);
        assert!(code.is_empty());
        assert_eq!(append(&mut code,1,Instruction::Square(0)),Some(1));
        assert_eq!(append(&mut code,1,Instruction::Mul(0,1)),Some(2));
        assert_eq!(code.len(),2);
    }

    #[test]
    fn checked_matmul_exact_plan() {
        for rows in 1..5 { for inner in 1..5 { for cols in 1..5 {
            let p = matmul_plan(rows,inner,cols).unwrap();
            let left=rows*inner;
            let inputs=left+inner*cols;
            let mut cursor=0;
            assert_eq!(p.inputs,inputs);
            for r in 0..rows { for c in 0..cols {
                let mut acc=0;
                for k in 0..inner {
                    assert!(matches!(p.code[cursor],Instruction::Mul(a,b) if a==r*inner+k && b==left+k*cols+c));
                    let product=inputs+cursor;
                    cursor+=1;
                    if k==0 { acc=product; } else {
                        assert!(matches!(p.code[cursor],Instruction::Add(a,b) if a==acc && b==product));
                        acc=inputs+cursor;
                        cursor+=1;
                    }
                }
                assert_eq!(p.outputs[r*cols+c],acc);
            }}
            assert_eq!(cursor,p.code.len());
            assert_eq!(p.outputs.len(),rows*cols);
        }}}
    }

    #[test]
    fn policy_boundaries() {
        use seed_policy::*;
        assert_eq!(tape_len(0,0,0,0),None);
        assert_eq!(tape_len(LIMIT, LIMIT, 0, LIMIT),Some(LIMIT));
        assert_eq!(tape_len(LIMIT, LIMIT, 1, LIMIT+1),None);
        assert_eq!(tape_len(usize::MAX,usize::MAX,usize::MAX,0),None);
        assert_eq!(tape_len(1,0,0,1),None);
        assert_eq!(tape_len(1,1,0,2),None);
        for w in [0, SIGN,1,SIGN|1,0x7fefffffffffffff,0xffefffffffffffff,0x7ff0000000000000,0xfff0000000000000,0x7ff8000000000001,0xfff0000000000001] {
            assert_eq!(finite(w), finite_word(w));
            assert_eq!(mask_direction(w,0,false),if finite_word(w) {Some(0)} else {None});
            assert_eq!(mask_direction(0,w,true),if finite_word(w) {Some(w)} else {None});
            assert_eq!(mask_direction(0,w,false),if finite_word(w) {Some(0)} else {None});
        }
        assert_eq!(reduction_extent((LIMIT+1)/2,Reduction::Sum),Some(((LIMIT+1)/2,(LIMIT+1)/2-1,LIMIT-1)));
        assert_eq!(reduction_extent(LIMIT/2+1,Reduction::Sum),None);
        assert_eq!(reduction_extent((LIMIT-1)/2,Reduction::Mean),Some((LIMIT/2,LIMIT/2-1,LIMIT-1)));
        assert_eq!(reduction_extent(LIMIT/2,Reduction::Mean),None);
        let n=(LIMIT-3)/5;
        assert_eq!(reduction_extent(n,Reduction::SampleSd),Some((n+2,4*n+1,5*n+3)));
        assert_eq!(reduction_extent(n+1,Reduction::SampleSd),None);
        assert_eq!(reduction_extent(1,Reduction::SampleSd),None);
        assert_eq!(matmul_extent(usize::MAX,1,1),None);
        assert_eq!(matmul_extent(1,1,0),None);
        assert_eq!(matmul_extent(LIMIT, LIMIT, LIMIT),None);
    }
    #[test]
    fn matmul_layout() {
        for r in 1..7 { for k in 1..7 { for c in 1..7 {
            let p = matmul_plan(r,k,c).unwrap();
            let (left,right,inputs,per,total)=seed_policy::matmul_extent(r,k,c).unwrap();
            assert_eq!((left,right,inputs,per,total),(r*k,k*c,r*k+k*c,2*k-1,p.inputs+p.code.len()));
            assert_eq!(p.outputs.len(),r*c);
            for i in 0..r { for j in 0..c {
                let base=(i*c+j)*(2*k-1);
                assert_eq!(p.outputs[i*c+j],p.inputs+base+2*k-2);
                assert!(matches!(p.code[base],Instruction::Mul(a,b) if a==i*k && b==left+j));
                for t in 1..k {
                    let product=base+2*t-1;
                    assert!(matches!(p.code[product],Instruction::Mul(a,b) if a==i*k+t && b==left+t*c+j));
                    assert!(matches!(p.code[product+1],Instruction::Add(a,b) if a==inputs+product-1 && b==inputs+product));
                }
            }}
        }}}
    }
    #[test]
    fn matmul_variable_weighted_gradient_hvp() {
        // A 2x2, B 2x2; A' = 0, B' = [1,2;3,4], W' nonzero.
        let p=matmul_plan(2,2,2).unwrap();
        let x=[word(1.,0.),word(2.,0.),word(3.,0.),word(4.,0.),word(5.,1.),word(6.,2.),word(7.,3.),word(8.,4.)];
        let mut seeds=vec![word(0.,0.);p.inputs+p.code.len()];
        for (i,&j) in p.outputs.iter().enumerate() { seeds[j]=word((i+1) as f64,1.); }
        let (trace,adj)=seeded_ad(&x,&[true;8],&p.code,&seeds).unwrap();
        for (i,(v,d)) in [(19.,7.),(22.,10.),(43.,15.),(50.,22.)].into_iter().enumerate() {
            exact(trace[p.outputs[i]].0,v); exact(trace[p.outputs[i]].1,d);
        }
        for (i,(g,h)) in [(17.,16.),(23.,26.),(39.,22.),(53.,40.),(10.,4.),(14.,4.),(14.,6.),(20.,6.)].into_iter().enumerate() {
            exact(adj[i].0,g); exact(adj[i].1,h);
        }
    }
    #[test]
    fn dot_and_sum() {
        let p=dot_plan(2).unwrap();
        let x=[word(2.,1.),word(3.,2.),word(4.,3.),word(5.,4.)];
        let mut seeds=vec![word(0.,0.);p.inputs+p.code.len()]; seeds[p.outputs[0]]=word(1.,0.);
        let (trace,adj)=seeded_ad(&x,&[true;4],&p.code,&seeds).unwrap();
        exact(trace[p.outputs[0]].0,23.); exact(trace[p.outputs[0]].1,32.);
        for (i,(g,h)) in [(4.,3.),(5.,4.),(2.,1.),(3.,2.)].into_iter().enumerate() {
            exact(adj[i].0,g); exact(adj[i].1,h);
        }
        let p=reduction_plan(2,Reduction::Sum).unwrap();
        let mut seeds=vec![word(0.,0.);p.tape_len()]; seeds[p.outputs[0]]=word(2.,3.);
        let (trace,adj)=p.evaluate(&x[..2],&[true;2],&seeds).unwrap();
        exact(trace[p.outputs[0]].0,5.); exact(trace[p.outputs[0]].1,3.);
        for a in &adj[..2] { exact(a.0,2.); exact(a.1,3.); }
    }

}
