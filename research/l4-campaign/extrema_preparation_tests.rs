use super::*;
use preparation::prepare_extremum;

fn word(v: f64, d: f64) -> ActiveWord { ActiveWord { value:v.to_bits(), direction:d.to_bits() } }
fn raw(v: f64, d: f64) -> KeyInput { KeyInput { value:v.to_bits(), direction:d.to_bits() } }

// Independent numerical order, including equality of the two signed zeros.
// This does not call any existing native key, scan or seed helper.
fn winner(xs: &[KeyInput], len: usize, maximum: bool) -> Option<usize> {
    if xs.len()!=len || xs.is_empty() || xs.len()>MAX_NODES || xs.iter().any(|x|
        !f64::from_bits(x.value).is_finite() || !f64::from_bits(x.direction).is_finite()) { return None; }
    (0..xs.len()).find(|&i| (0..xs.len()).all(|j| i==j || {
        let a=f64::from_bits(xs[i].value); let b=f64::from_bits(xs[j].value);
        if maximum { a>b } else { a<b }
    }))
}

#[test]
fn exact_preparation_oracle() {
    let values=[-3.,-0.,0.,f64::from_bits(1),2.,f64::INFINITY,f64::NAN];
    for n in 1..=4usize {
        for pattern in 0..values.len().pow(n as u32) {
            let mut k=pattern;
            let xs: Vec<_>=(0..n).map(|i| { let x=raw(values[k%values.len()],i as f64-1.); k/=values.len(); x }).collect();
            for maximum in [false,true] {
                let expected=winner(&xs,n,maximum).map(|b| (b,(0..n).map(|j| if b==j {(17,29)} else {(0,0)}).collect::<Vec<_>>()));
                assert_eq!(prepare_extremum(&xs,n,maximum,(17,29),(0,0)),expected);
            }
        }
    }
}

#[test]
fn reject_shape_and_nonfinite() {
    assert!(prepare_extremum::<u8>(&[],0,false,1,0).is_none());
    let xs=[raw(-1.,1.),raw(2.,2.)];
    for len in [0,1,3,usize::MAX] {
        assert!(prepare_extremum(&xs,len,false,1,0).is_none());
    }
    assert_eq!(prepare_extremum(&xs,2,false,1,0),Some((0,vec![1,0])));
    for i in 0..2 { for bad in [f64::INFINITY,f64::NEG_INFINITY,f64::NAN] {
        let mut a=[raw(-1.,1.),raw(2.,2.)]; a[i].value=bad.to_bits();
        let mut b=[raw(-1.,1.),raw(2.,2.)]; b[i].direction=bad.to_bits();
        for maximum in [false,true] {
            assert!(prepare_extremum(&a,2,maximum,1,0).is_none());
            assert!(prepare_extremum(&b,2,maximum,1,0).is_none());
        }
    }}
}

#[test]
fn signed_zero_and_nonwinning_ties() {
    let xs=[raw(-0.,-0.),raw(0.,0.),raw(1.,2.)];
    assert!(prepare_extremum(&xs,3,false,7,0).is_none());
    assert_eq!(prepare_extremum(&xs,3,true,7,0),Some((2,vec![0,0,7])));
    let xs=[raw(-2.,0.),raw(1.,0.),raw(1.,0.)];
    assert_eq!(prepare_extremum(&xs,3,false,7,0),Some((0,vec![7,0,0])));
    assert!(prepare_extremum(&xs,3,true,7,0).is_none());
}

#[test]
fn exact_capacity() {
    let mut xs: Vec<_>=(0..MAX_NODES).map(|_|raw(1.,0.)).collect();
    xs[MAX_NODES-1]=raw(-1.,0.);
    let (b,seeds)=prepare_extremum(&xs,MAX_NODES,false,7u8,0u8).unwrap();
    assert_eq!(b,MAX_NODES-1); assert_eq!(seeds.len(),MAX_NODES);
    assert!(seeds[..b].iter().all(|&x|x==0)); assert_eq!(seeds[b],7);
    xs.push(raw(-2.,0.));
    assert!(prepare_extremum(&xs,MAX_NODES+1,false,7u8,0u8).is_none());
}

#[test]
fn staged_ad_equivalence() {
    let vals=[-3.,-0.,0.,2.,4.];
    for v0 in vals { for v1 in vals { for v2 in vals {
        let xs=[word(v0,1.),word(v1,2.),word(v2,3.)];
        let raw=[raw(v0,1.),raw(v1,2.),raw(v2,3.)];
        for m in 0..8 { for maximum in [false,true] {
            let active=[m&1!=0,m&2!=0,m&4!=0];
            let weight=word(2.,3.);
            let expected=winner(&raw,3,maximum).and_then(|b| {
                let mut seeds=[word(0.,0.);3]; seeds[b]=weight;
                seeded_ad(&xs,&active,&[],&seeds).map(|r|(b,r))
            });
            let observed=extrema_prepared_ad(&xs,&active,maximum,weight);
            assert_eq!(observed,expected);
            assert_eq!(observed,extrema_ad(&xs,&active,maximum,weight));
            if let Some((b,(trace,adj)))=observed {
                for i in 0..3 {
                    assert_eq!(f64::from_bits(trace[i].0.estimate()),f64::from_bits(xs[i].value));
                    // The certified core may canonicalize zero-valued bounds;
                    // for exact values use a numerical comparison.
                    assert_eq!(f64::from_bits(trace[i].1.estimate()),if active[i] {i as f64+1.} else {0.});
                    let g=if active[i] && i==b {2.} else {0.};
                    let h=if active[i] && i==b {3.} else {0.};
                    assert_eq!(f64::from_bits(adj[i].0.estimate()),g);
                    assert_eq!(f64::from_bits(adj[i].1.estimate()),h);
                }
            }
        }}
    }}}
}

#[test]
fn staged_ad_rejection() {
    let xs=[word(-1.,1.),word(2.,2.)];
    assert!(extrema_prepared_ad(&xs,&[],false,word(1.,0.)).is_none());
    assert!(extrema_prepared_ad(&xs,&[true;2],false,word(f64::NAN,0.)).is_none());
    assert!(extrema_prepared_ad(&xs,&[false;2],false,word(1.,f64::INFINITY)).is_none());
    let xs=[word(-1.,f64::NAN),word(2.,2.)];
    assert!(extrema_prepared_ad(&xs,&[false,true],false,word(1.,0.)).is_none());
}
