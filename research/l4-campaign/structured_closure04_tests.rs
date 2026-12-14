use super::*;

fn word(v: f64, d: f64) -> ActiveWord { ActiveWord { value: v.to_bits(), direction: d.to_bits() } }

#[test]
fn finite_key_exact() {
    let mut words = vec![0, SIGN, 1, SIGN+1, 0x7fefffffffffffff, 0xffefffffffffffff,
                         f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits(), f64::NAN.to_bits(), u64::MAX];
    let mut state = 0x42c8fdea9a1f5531u64;
    for _ in 0..100_000 {
        state ^= state << 13; state ^= state >> 7; state ^= state << 17;
        words.push(state);
    }
    for w in words {
        for maximum in [false,true] {
            let expected = if f64::from_bits(w).is_finite() {
                let key = order_key(if w & !SIGN == 0 { 0 } else { w });
                Some(if maximum { !key } else { key })
            } else { None };
            assert_eq!(grid::finite_key(w,maximum),expected);
        }
    }
}

#[test]
fn key_array_rejection_and_order() {
    let words = [grid::KeyInput { value: SIGN, direction: 0 },
                 grid::KeyInput { value: 0, direction: SIGN },
                 grid::KeyInput { value: 1, direction: 0 }];
    for maximum in [false,true] {
        let keys = grid::finite_keys(&words,maximum).unwrap();
        assert_eq!(keys[0],keys[1]);
        assert_eq!(selection::unique_min_key(&keys),if maximum { Some(2) } else { None });
        assert!(grid::finite_keys(&[],maximum).is_none());
        for i in 0..words.len() {
            let mut bad = words;
            bad[i].direction = f64::INFINITY.to_bits();
            assert!(grid::finite_keys(&bad,maximum).is_none());
            bad = words;
            bad[i].value = f64::NAN.to_bits();
            assert!(grid::finite_keys(&bad,maximum).is_none());
        }
    }
}

#[test]
fn matrix_grid_plan_equivalence() {
    for r in 1..=7 { for k in 1..=7 { for c in 1..=7 {
        let a = matmul_grid_plan(r,k,c).unwrap();
        let b = matmul_plan(r,k,c).unwrap();
        assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
    } } }
    for (r,k,c) in [(1,1,(MAX_NODES-1)/2),(1,174763,1),(1024,2,128)] {
        let a = matmul_grid_plan(r,k,c).unwrap();
        let b = matmul_plan(r,k,c).unwrap();
        assert_eq!((a.inputs,a.code,a.outputs),(b.inputs,b.code,b.outputs));
    }
    for (r,k,c) in [(0,1,1),(1,0,1),(1,1,0),(MAX_NODES,1,1),(usize::MAX,1,1)] {
        assert!(matmul_grid_plan(r,k,c).is_none());
    }
}

#[test]
fn extrema_grid_ad_equivalence() {
    for a in [-2.,-0.,0.,1.,3.] { for b in [-2.,-0.,0.,1.,3.] {
        let inputs = [word(a,1.),word(b,2.)];
        for active in [[true;2],[false,true],[false;2]] { for maximum in [false,true] {
            assert_eq!(extrema_grid_ad(&inputs,&active,maximum,word(2.,3.)),
                       extrema_ad(&inputs,&active,maximum,word(2.,3.)));
        } }
    } }
    assert!(extrema_grid_ad(&[word(1.,f64::NAN)],&[false],false,word(1.,0.)).is_none());
}

#[test]
fn matrix_grid_seeded_ad_equivalence() {
    let a = matmul_grid_plan(2,2,2).unwrap();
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
