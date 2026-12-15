//! Independent small-graph checks for the exact staged seeded_ad wrapper.
use super::*;

fn word(v: f64, d: f64) -> ActiveWord {
    ActiveWord { value: v.to_bits(), direction: d.to_bits() }
}
fn pair(p: BoundedPair, v: f64, d: f64) {
    for (x,expected) in [(p.0,v),(p.1,d)] {
        assert_eq!(f64::from_bits(x.estimate()),expected);
        assert!(f64::from_bits(x.lower()) <= expected && expected <= f64::from_bits(x.upper()));
    }
}

#[test]
fn dense_weighted_oracle() {
    // Objective 3*x + 2*x*y + 5*y*y; variable weight directions.
    let x=[word(2.,4.),word(3.,7.)];
    let code=[Instruction::Mul(0,1),Instruction::Square(1)];
    let seeds=[word(3.,11.),word(0.,0.),word(2.,13.),word(5.,17.)];
    let (tr,a)=seeded_ad(&x,&[true,true],&code,&seeds).unwrap();
    assert_eq!(tr.len(),4); assert_eq!(a.len(),4);
    pair(tr[2],6.,26.); pair(tr[3],9.,42.);
    pair(a[0],9.,64.); // 11 + 13*3 + 2*7
    pair(a[1],34.,206.); // 13*2 + 2*4 + 17*6 + 5*14
    pair(a[2],2.,13.); pair(a[3],5.,17.);
}

#[test]
fn masking_and_projection_frame() {
    let x=[word(2.,4.),word(3.,7.)];
    let code=[Instruction::Mul(0,1)];
    let seeds=[word(3.,11.),word(5.,17.),word(2.,13.)];
    let (tr,a)=seeded_ad(&x,&[true,false],&code,&seeds).unwrap();
    pair(tr[1],3.,0.); pair(tr[2],6.,12.);
    pair(a[0],9.,50.); pair(a[2],2.,13.);
    assert_eq!(a[1],(constant(0),constant(0)));
    let (_,a0)=seeded_ad(&x,&[false,false],&code,&seeds).unwrap();
    assert_eq!(&a0[..2],&[(constant(0),constant(0));2]);
    pair(a0[2],2.,13.);
}

#[test]
fn inactive_signed_zero_and_nonfinite() {
    let x=[word(-0.,-0.),word(-0.,-0.)];
    let seeds=[word(1.,2.),word(3.,4.)];
    let (tr,a)=seeded_ad(&x,&[true,false],&[],&seeds).unwrap();
    assert_eq!(tr[0].0.estimate(),SIGN); assert_eq!(tr[0].1.estimate(),SIGN);
    assert_eq!(tr[1].0.estimate(),SIGN); assert_eq!(tr[1].1.estimate(),0);
    assert_eq!(a[1],(constant(0),constant(0)));
    for bad in [f64::NAN,f64::INFINITY,f64::NEG_INFINITY] {
        assert!(seeded_ad(&[word(1.,bad)],&[false],&[],&seeds[..1]).is_none());
        assert!(seeded_ad(&[word(bad,0.)],&[false],&[],&seeds[..1]).is_none());
        assert!(seeded_ad(&[word(1.,0.)],&[false],&[],&[word(0.,bad)]).is_none());
    }
}

#[test]
fn rejection_and_unseeded_branch() {
    let x=[word(0.,0.)];let s=[word(0.,0.),word(0.,0.)];
    assert!(seeded_ad(&x,&[false],&[Instruction::Reciprocal(0)],&s).is_none());
    assert!(seeded_ad(&x,&[true],&[Instruction::Neg(1)],&s).is_none());
    assert!(seeded_ad(&x,&[],&[],&s[..1]).is_none());
    assert!(seeded_ad(&x,&[true],&[],&s).is_none());
    assert!(seeded_ad(&[],&[],&[],&[]).is_none());
    assert!(seeded_ad(&[],&[],&[Instruction::Neg(0)],&s[..1]).is_none());
}

#[test]
fn repeated_operand_and_variable_seed() {
    let x=[word(2.,3.)];let s=[word(7.,11.),word(5.,13.)];
    let (tr,a)=seeded_ad(&x,&[true],&[Instruction::Mul(0,0)],&s).unwrap();
    pair(tr[1],4.,12.); pair(a[0],27.,93.); pair(a[1],5.,13.);
}

#[test]
fn exact_shape_capacity() {
    // Test the actual guard at the exact limit without allocating giant tapes.
    assert_eq!(seed_policy::tape_len(MAX_NODES,MAX_NODES,0,MAX_NODES),Some(MAX_NODES));
    assert_eq!(seed_policy::tape_len(MAX_NODES,MAX_NODES,1,MAX_NODES+1),None);
    assert_eq!(seed_policy::tape_len(usize::MAX,usize::MAX,usize::MAX,0),None);
    let x=[word(2.,0.)]; let seeds=[word(0.,0.)];
    let (tr,a)=seeded_ad(&x,&[true],&[],&seeds).unwrap();
    pair(tr[0],2.,0.);pair(a[0],0.,0.);
}
