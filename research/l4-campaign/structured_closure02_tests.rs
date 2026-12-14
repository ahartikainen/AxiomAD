use super::*;

fn word(v: f64, d: f64) -> ActiveWord { ActiveWord { value:v.to_bits(), direction:d.to_bits() } }

fn minimum(keys: &[u64]) -> Option<usize> {
    let value = keys.iter().min()?;
    let mut matching = keys.iter().enumerate().filter(|(_,key)| *key == value);
    let first = matching.next()?.0;
    if matching.next().is_some() { None } else { Some(first) }
}

#[test]
fn unique_min_exact() {
    for n in 1..=7 {
        for value in 0..3usize.pow(n as u32) {
            let mut k = value;
            let keys: Vec<u64> = (0..n).map(|_| { let d = k%3; k/=3; d as u64 }).collect();
            assert_eq!(selection::unique_min_key(&keys),minimum(&keys));
            let reverse: Vec<_> = keys.iter().map(|x| !x).collect();
            assert_eq!(selection::unique_min_key(&reverse),minimum(&reverse));
        }
    }
    assert_eq!(selection::unique_min_key(&[u64::MAX]),Some(0));
    assert_eq!(selection::unique_min_key(&[0,0]),None);
    assert_eq!(selection::unique_min_key(&[1,1,0]),Some(2));
    assert_eq!(selection::unique_min_key(&[u64::MAX,0,1,1]),Some(1));
    assert_eq!(selection::unique_min_key(&[]),None);
    let mut keys = vec![u64::MAX; MAX_NODES];
    keys[MAX_NODES-1] = 0;
    assert_eq!(selection::unique_min_key(&keys),Some(MAX_NODES-1));
    keys.push(1);
    assert_eq!(selection::unique_min_key(&keys),None);
}

#[test]
fn extrema_adapter_equivalence() {
    let vals = [-2.,-0.,0.,1.,3.];
    for a in vals { for b in vals { for c in vals {
        let inputs = [word(a,1.),word(b,2.),word(c,4.)];
        for active in [[true;3],[false,true,false],[false;3]] {
            for maximum in [false,true] {
                let expected = extrema_ad(&inputs,&active,maximum,word(2.,3.));
                let actual = extrema_keys_ad(&inputs,&active,maximum,word(2.,3.));
                assert_eq!(actual,expected);
                let mut winners = (0..3).filter(|&j| (0..3).all(|k| j==k ||
                    if maximum { f64::from_bits(inputs[j].value)>f64::from_bits(inputs[k].value) }
                    else { f64::from_bits(inputs[j].value)<f64::from_bits(inputs[k].value) }));
                assert_eq!(actual.as_ref().map(|v| v.0),winners.next());
                assert!(winners.next().is_none());
            }
        }
    } } }
    let extremes = [word(-f64::MAX,0.),word(-f64::from_bits(1),0.),word(0.,0.),
                    word(f64::from_bits(1),0.),word(f64::MAX,0.)];
    for maximum in [false,true] {
        assert_eq!(extrema_keys_ad(&extremes,&[true;5],maximum,word(1.,0.)),
                   extrema_ad(&extremes,&[true;5],maximum,word(1.,0.)));
        assert!(extrema_keys_ad(&[word(f64::INFINITY,0.)],&[true],maximum,word(1.,0.)).is_none());
        assert!(extrema_keys_ad(&[word(0.,f64::NAN)],&[false],maximum,word(1.,0.)).is_none());
        assert!(extrema_keys_ad(&[word(0.,0.)],&[true],maximum,word(f64::NAN,0.)).is_none());
        assert!(extrema_keys_ad(&[word(0.,0.)],&[],maximum,word(1.,0.)).is_none());
    }
}

fn decode(block: Vec<selection::DotOp>) -> Vec<Instruction> {
    block.into_iter().map(|op| match op {
        selection::DotOp::Mul(a,b) => Instruction::Mul(a,b),
        selection::DotOp::Add(a,b) => Instruction::Add(a,b),
    }).collect()
}

#[test]
fn dot_exact_schedule() {
    for n in (1..=64).chain([257,4096,(MAX_NODES-2)/2]) {
        let operands: Vec<_> = (0..n).map(|i| selection::Operand {left:i%2,right:(i+1)%2}).collect();
        let (block,output) = selection::dot_block(&operands,2).unwrap();
        let actual = decode(block);
        let mut expected = Vec::new();
        for j in 0..n {
            expected.push(Instruction::Mul(j%2,(j+1)%2));
            if j>0 { expected.push(Instruction::Add(2*j,2*j+1)); }
        }
        assert_eq!(actual,expected);
        assert_eq!(output,2*n);
    }
    let (block,output) = selection::dot_block(&[selection::Operand {left:0,right:0}],MAX_NODES-1).unwrap();
    assert_eq!(decode(block),vec![Instruction::Mul(0,0)]);
    assert_eq!(output,MAX_NODES-1);
}

#[test]
fn dot_rejection() {
    let good = selection::Operand {left:0,right:1};
    assert!(selection::dot_block(&[],2).is_none());
    assert!(selection::dot_block(&[good],0).is_none());
    assert!(selection::dot_block(&[good],MAX_NODES).is_none());
    assert!(selection::dot_block(&[good],usize::MAX).is_none());
    assert!(selection::dot_block(&[good,good],MAX_NODES-2).is_none());
    for i in 0..3 {
        for bad in [selection::Operand {left:2,right:0},selection::Operand {left:0,right:2},selection::Operand {left:usize::MAX,right:0}] {
            let mut pairs = [good;3];
            pairs[i] = bad;
            assert!(selection::dot_block(&pairs,2).is_none());
        }
    }
    assert!(selection::dot_block(&vec![good;MAX_NODES+1],2).is_none());
}

#[test]
fn matrix_block_equivalence() {
    for rows in 1..=8 { for inner in 1..=8 { for cols in 1..=8 {
        let a = matmul_blocks(rows,inner,cols).unwrap();
        let b = matmul_plan(rows,inner,cols).unwrap();
        assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
    } } }
    for (r,k,c) in [(1,1,(MAX_NODES-1)/2),(1,174763,1),(1024,2,128)] {
        let a = matmul_blocks(r,k,c).unwrap();
        let b = matmul_plan(r,k,c).unwrap();
        assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
    }
    for (r,k,c) in [(0,1,1),(1,0,1),(1,1,0),(MAX_NODES,1,1),(usize::MAX,1,1)] {
        assert!(matmul_blocks(r,k,c).is_none());
    }
}

#[test]
fn matrix_block_seeded_ad() {
    let a = matmul_blocks(2,2,2).unwrap();
    let b = matmul_plan(2,2,2).unwrap();
    let x = [word(1.,2.),word(3.,4.),word(5.,6.),word(7.,8.),word(2.,3.),word(4.,5.),word(6.,7.),word(8.,9.)];
    for active in [[true;8],[false,true,false,true,true,false,true,false],[false;8]] {
        let mut seeds = vec![word(0.,0.);a.inputs+a.code.len()];
        for (i,&j) in a.outputs.iter().enumerate() { seeds[j] = word(i as f64+1.,2.*i as f64-1.); }
        let expected = seeded_ad(&x,&active,&b.code,&seeds);
        assert!(expected.is_some());
        assert_eq!(seeded_ad(&x,&active,&a.code,&seeds),expected);
    }
}
