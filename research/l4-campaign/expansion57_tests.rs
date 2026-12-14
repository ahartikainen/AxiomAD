//! Independent regressions for the staged native loops and extrema policy.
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
fn projection_full_frame() {
    assert_eq!(project_inactive(&[true,false], vec![1,2,3,4], 0), Some(vec![1,0,3,4]));
    assert_eq!(project_inactive(&[], vec![1,2,3], 0), Some(vec![1,2,3]));
    assert_eq!(project_inactive(&[true,false], vec![1], 0), None);
    assert_eq!(project_inactive(&[], vec![1; MAX_NODES+1], 0), None);
}
#[test]
fn prefix_exact_and_reject() {
    assert_eq!(reduction_prefix(3,5,true,true), Some((vec![Instruction::Mul(0,1),Instruction::Mul(5,2)],vec![0,5,6],6)));
    assert_eq!(reduction_prefix(3,5,false,false), Some((vec![Instruction::Add(0,1),Instruction::Add(5,2)],vec![],6)));
    assert_eq!(reduction_prefix(1,MAX_NODES,false,true), Some((vec![],vec![0],0)));
    assert_eq!(reduction_prefix(0,1,false,false), None);
    assert_eq!(reduction_prefix(3,2,false,false), None);
    assert_eq!(reduction_prefix(2,MAX_NODES,false,false), None);
    assert_eq!(reduction_prefix(1,MAX_NODES+1,false,false), None);
}
#[test]
fn extrema_unique_weighted() {
    let x = [word(-2.,3.),word(4.,5.),word(1.,7.)];
    let (idx,(trace,adj)) = extrema_ad(&x,&[true,true,false],true,word(2.,6.)).unwrap();
    assert_eq!(idx,1);
    exact(trace[idx].0,4.); exact(trace[idx].1,5.);
    exact(adj[1].0,2.); exact(adj[1].1,6.);
    exact(adj[0].0,0.); exact(adj[0].1,0.);
    exact(adj[2].0,0.); exact(adj[2].1,0.);
    let (idx,(_,adj)) = extrema_ad(&x,&[false,true,true],false,word(2.,6.)).unwrap();
    assert_eq!(idx,0);
    exact(adj[0].0,0.); exact(adj[0].1,0.);
}
#[test]
fn extrema_ties() {
    assert!(extrema_ad(&[word(-0.,1.),word(0.,2.)],&[true,true],true,word(1.,0.)).is_none());
    assert!(extrema_ad(&[word(1.,1.),word(1.,2.)],&[true,true],false,word(1.,0.)).is_none());
    assert_eq!(extrema_ad(&[word(1.,0.),word(1.,0.),word(2.,0.)],&[true;3],true,word(1.,0.)).unwrap().0,2);
    assert_eq!(extrema_ad(&[word(2.,0.),word(2.,0.),word(1.,0.)],&[true;3],false,word(1.,0.)).unwrap().0,2);
}
#[test]
fn extrema_rejections() {
    assert!(extrema_ad(&[],&[],true,word(1.,0.)).is_none());
    assert!(extrema_ad(&[word(1.,0.)],&[],true,word(1.,0.)).is_none());
    assert!(extrema_ad(&[word(1.,f64::NAN)],&[false],true,word(1.,0.)).is_none());
    assert!(extrema_ad(&[word(f64::INFINITY,0.)],&[true],true,word(1.,0.)).is_none());
    assert!(extrema_ad(&[word(1.,0.)],&[true],true,word(f64::NAN,0.)).is_none());
}
#[test]
fn extrema_reselect() {
    let a = [word(1.,0.),word(2.,0.)];
    let b = [word(3.,0.),word(2.,0.)];
    assert_eq!(extrema_ad(&a,&[true;2],true,word(1.,0.)).unwrap().0,1);
    assert_eq!(extrema_ad(&b,&[true;2],true,word(1.,0.)).unwrap().0,0);
}
