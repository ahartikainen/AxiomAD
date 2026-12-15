use super::*;

// Independent nested-loop oracle. It does not call grid, dot_block, append,
// or the candidate adapter. Use u128 for independent extent arithmetic.
fn oracle(rows: usize, inner: usize, cols: usize) -> Option<Plan> {
    let (r,k,c) = (rows as u128,inner as u128,cols as u128);
    if r == 0 || k == 0 || c == 0 || [r,k,c].into_iter().any(|n| n > 1_048_576) { return None; }
    let inputs = r*k+k*c;
    let total = inputs+r*c*(2*k-1);
    if total > 1_048_576 { return None; }
    let inputs = inputs as usize;
    let mut code = Vec::new();
    let mut outputs = Vec::new();
    for i in 0..rows {
        for j in 0..cols {
            let mut last = 0;
            for k in 0..inner {
                let prod = inputs+code.len();
                code.push(Op::Mul(i*inner+k, rows*inner+k*cols+j));
                if k == 0 { last = prod; }
                else {
                    let sum = inputs+code.len();
                    code.push(Op::Add(last,prod));
                    last = sum;
                }
            }
            outputs.push(last);
        }
    }
    Some(Plan { inputs,code,outputs })
}

#[test]
fn exact_matrix_plan() {
    for r in 0..=8 { for k in 0..=8 { for c in 0..=8 {
        assert_eq!(matmul_assembly_plan(r,k,c),oracle(r,k,c));
    } } }
}

#[test]
fn exact_capacity_and_rejection() {
    for (r,k,c) in [(1,1,524287),(1,1,524288),(1,174763,1),(1,174764,1),
                    (128,64,32),(1024,2,128),(1024,2,129),(usize::MAX,1,1),
                    (1,usize::MAX,1),(1,1,usize::MAX)] {
        assert_eq!(matmul_assembly_plan(r,k,c),oracle(r,k,c));
    }
    // Exact capacity is permitted for a prefix with one remaining word.
    let p = assembly::Assembly { code: vec![7u8;assembly::LIMIT-2],outputs: vec![] };
    let q = assembly::append_block(1,1,assembly::LIMIT,1,p,&[9],assembly::LIMIT-1).unwrap();
    assert_eq!(q.code.len(),assembly::LIMIT-1);
    assert_eq!(q.code.last(),Some(&9));
    assert!(assembly::finish(1,assembly::LIMIT,1,q).is_some());
}

#[test]
fn append_prefix_and_order() {
    let p = assembly::Assembly { code:vec![10,11],outputs:vec![4] };
    let q = assembly::append_block(3,3,8,2,p,&[20,21,22],7).unwrap();
    assert_eq!(q.code,vec![10,11,20,21,22]);
    assert_eq!(q.outputs,vec![4,7]);
    assert!(assembly::finish(3,8,2,q).is_some());
}

#[test]
fn append_guards() {
    let make = || assembly::Assembly { code:vec![1,2], outputs:vec![3] };
    assert!(assembly::append_block(2,2,6,2,make(),&[3,4],5).is_some());
    assert!(assembly::append_block(2,2,6,2,make(),&[3,4],4).is_none());
    assert!(assembly::append_block(2,2,6,1,make(),&[3,4],5).is_none());
    assert!(assembly::append_block(2,2,5,2,make(),&[3,4],5).is_none());
    assert!(assembly::append_block(2,2,6,2,make(),&[3],5).is_none());
    assert!(assembly::append_block(2,0,6,2,make(),&[],3).is_none());
    assert!(assembly::append_block(usize::MAX,2,6,2,make(),&[3,4],5).is_none());
    assert!(assembly::append_block(2,2,usize::MAX,2,make(),&[3,4],5).is_none());
    assert!(assembly::append_block(2,2,6,usize::MAX,make(),&[3,4],5).is_none());
    assert!(assembly::append_block(2,2,6,2,make(),&[3,4],usize::MAX).is_none());
}

#[test]
fn finish_guards() {
    let make = || assembly::Assembly { code:vec![1,2], outputs:vec![3] };
    assert!(assembly::finish(2,4,1,make()).is_some());
    assert!(assembly::finish(2,4,2,make()).is_none());
    assert!(assembly::finish(2,3,1,make()).is_none());
    assert!(assembly::finish(usize::MAX,4,1,make()).is_none());
    assert!(assembly::finish(2,usize::MAX,1,make()).is_none());
}
