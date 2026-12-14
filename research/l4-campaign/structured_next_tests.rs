use super::*;

fn word(v: f64, d: f64) -> ActiveWord {
    ActiveWord { value:v.to_bits(), direction:d.to_bits() }
}

#[test]
fn selected_dense_exact() {
    for n in 1..=64 {
        for k in 0..n {
            let actual = workspace::selected_seed(n,k,17u64,5u64).unwrap();
            let expected: Vec<_> = (0..n).map(|j| if j == k {17} else {5}).collect();
            assert_eq!(actual,expected);
        }
    }
    let large = workspace::selected_seed(MAX_NODES,MAX_NODES-1,17u64,5u64).unwrap();
    assert_eq!(large.len(),MAX_NODES);
    assert_eq!(large[MAX_NODES-1],17);
    assert!(large[..MAX_NODES-1].iter().all(|&x| x == 5));
    assert!(workspace::selected_seed(0,0,17,5).is_none());
    assert!(workspace::selected_seed(MAX_NODES+1,0,17,5).is_none());
    assert!(workspace::selected_seed(1,1,17,5).is_none());
    assert!(workspace::selected_seed(usize::MAX,0,17,5).is_none());
}

#[test]
fn selected_ad_matches_dense() {
    let inputs = [word(2.,3.),word(4.,5.),word(1.,2.)];
    let code = [Instruction::Mul(0,1),Instruction::Add(3,2)];
    for active in [[true;3],[false,true,false],[false;3]] {
        for selected in 0..5 {
            let mut seeds = [word(0.,0.);5];
            seeds[selected] = word(2.,7.);
            let expected = seeded_ad(&inputs,&active,&code,&seeds);
            assert!(expected.is_some());
            assert_eq!(selected_ad(&inputs,&active,&code,selected,word(2.,7.)),expected);
        }
    }
    assert!(selected_ad(&inputs,&[true;3],&code,5,word(2.,7.)).is_none());
    assert!(selected_ad(&inputs,&[true;2],&code,0,word(2.,7.)).is_none());
    assert!(selected_ad(&inputs,&[true;3],&code,0,word(f64::NAN,0.)).is_none());
    assert!(selected_ad(&inputs,&[true;3],&[Instruction::Div(0,10)],0,word(1.,0.)).is_none());
}

#[test]
fn arena_exact_and_reject() {
    assert_eq!(workspace::arena_boundaries(&[2,0,3],4,9),Some(vec![4,6,6,9]));
    assert_eq!(workspace::arena_boundaries(&[],9,9),Some(vec![9]));
    assert_eq!(workspace::arena_boundaries(&[0,0],MAX_NODES,MAX_NODES),Some(vec![MAX_NODES;3]));
    assert!(workspace::arena_boundaries(&[2,4],4,9).is_none());
    assert!(workspace::arena_boundaries(&[usize::MAX],1,MAX_NODES).is_none());
    assert!(workspace::arena_boundaries(&[],2,1).is_none());
    assert!(workspace::arena_boundaries(&[],0,MAX_NODES+1).is_none());
    assert!(workspace::arena_boundaries(&vec![0;MAX_NODES],0,MAX_NODES).is_none());
    let many = workspace::arena_boundaries(&vec![1;MAX_NODES-1],0,MAX_NODES).unwrap();
    assert_eq!(many.len(),MAX_NODES);
    assert!(many.iter().enumerate().all(|(i,&v)| i == v));
}

#[test]
fn sd_complete_plan() {
    for n in (2..=128).chain([257,4096,(MAX_NODES-3)/5]) {
        let actual = sample_sd_plan(n).unwrap();
        let expected = reduction_plan(n,Reduction::SampleSd).unwrap();
        assert_eq!(actual.code,expected.code);
        assert_eq!(actual.outputs,expected.outputs);
        assert_eq!(actual.tape_len(),5*n+3);
        assert_eq!(actual.outputs(),&[5*n+2]);
        for (x,y) in actual.constants.iter().zip(&expected.constants) {
            assert_eq!((x.value,x.direction),(y.value,y.direction));
        }
    }
    for n in [0,1,(MAX_NODES-3)/5+1,usize::MAX] {
        assert!(sample_sd_plan(n).is_none());
        assert!(workspace::sample_sd_tail(n).is_none());
    }
}

#[test]
fn sd_evaluation() {
    let a = sample_sd_plan(3).unwrap();
    let b = reduction_plan(3,Reduction::SampleSd).unwrap();
    let mut seeds = vec![word(0.,0.);a.tape_len()];
    seeds[a.outputs()[0]] = word(2.,3.);
    let x = [word(-1.,1.),word(0.,2.),word(1.,4.)];
    let result = a.evaluate(&x,&[true,false,true],&seeds);
    assert!(result.is_some());
    assert_eq!(result,b.evaluate(&x,&[true,false,true],&seeds));
    assert!(a.evaluate(&[word(1.,0.);3],&[true;3],&seeds).is_none());
}

#[test]
fn matrix_complete_plan() {
    for rows in 1..=8 {
        for inner in 1..=8 {
            for cols in 1..=8 {
                let a = matmul_regions(rows,inner,cols).unwrap();
                let b = matmul_plan(rows,inner,cols).unwrap();
                assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
            }
        }
    }
    for (r,k,c) in [(1,1,(MAX_NODES-1)/2),(1,174763,1),(1024,2,128)] {
        let a = matmul_regions(r,k,c).unwrap();
        let b = matmul_plan(r,k,c).unwrap();
        assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
    }
    for (r,k,c) in [(0,1,1),(1,0,1),(1,1,0),(MAX_NODES,1,1),(usize::MAX,1,1)] {
        assert!(matmul_regions(r,k,c).is_none());
    }
}
