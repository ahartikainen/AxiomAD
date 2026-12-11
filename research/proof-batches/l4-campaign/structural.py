#!/usr/bin/env python3
"""Shared, non-scalar reference obligations for the master campaign."""
from pathlib import Path
from fractions import Fraction
import json
from generate import ROOT, BASE, HEADER

OUT=BASE/'l4-campaign-structure'
NS='AxiomADBatch.CampaignStructure'
NAT='''import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Omega
'''.replace('import Mathlib.Tactic.Omega\n','')  # omega comes from core
REAL='''import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
'''
PROBLEMS=[]; INDEX=[]
def add(name,labels,statement,proof,note,imports=NAT,scope='exact_reference',defs='',work=()):
    pid='campaign-structure-'+name.replace('_','-');mod='CampaignStructure'+''.join(x.title() for x in name.split('_'))
    path=OUT/(mod+'.lean.in')
    path.write_text(imports+'\n/-! '+note+' Exploratory only. -/\nnamespace '+NS+'\n'+HEADER+('\nopen scoped BigOperators\n' if 'BigOperators' in imports else '\n')+defs+'\ntheorem '+name+' '+statement+' := by\n  {{PROOF}}\n\nend '+NS+'\n')
    PROBLEMS.append(dict(id=pid,group='181-master-structure',module=mod,theorems=[NS+'.'+name],template=path.relative_to(ROOT).as_posix(),depends_on=[],timeout_seconds=300,candidates=[dict(id='designed',tactics=proof)]))
    INDEX.append(dict(id=pid,labels=labels.split(),scope=scope,note=note,work_items=list(work)))

def emit():
    OUT.mkdir(exist_ok=True)
    # Model independent discrete tags, including rejection of incompatible types.
    add('integer_comparison_partition','Equals__ NEquals__ Geq__ Greater__ Leq__ Less__',
        '(a b : Int) : (if a < b then (0 : Nat) else if a = b then 1 else 2) = 0 ↔ a < b',
        'by_cases h : a < b\n· simp [h]\n· by_cases e : a = b <;> simp [h,e]',
        'Strict-order comparison tag on exact integers; other exceptional floating-point policies remain.')
    add('integer_comparison_equal_tag','Equals__ NEquals__',
        '(a b : Int) : (if a < b then (0 : Nat) else if a = b then 1 else 2) = 1 ↔ a = b',
        'by_cases e : a = b\n· subst b; simp\n· by_cases h : a < b <;> simp [h,e]',
        'Equality tag cannot collide with strict-order tags.')
    add('integer_comparison_greater_tag','Geq__ Greater__ Leq__ Less__',
        '(a b : Int) : (if a < b then (0 : Nat) else if a = b then 1 else 2) = 2 ↔ b < a',
        'by_cases h : a < b\n· simp [h,show ¬ b < a by omega]\n· by_cases e : a = b\n  · subst b; simp\n  · simp [h,e,show b < a by omega]',
        'Greater-than tag corresponds to the remaining exact integer order case.')
    add('boolean_select_negation','PNot__',
        '{A : Type} (flag : Bool) (a b : A) : (if !flag then a else b) = (if flag then b else a)',
        'cases flag <;> rfl', 'Boolean NOT exchanges selected branches without changing branch values.')
    # Address contracts for shape operations that are distinct from the existing
    # row-major injectivity, packed-triangular and concatenate-span lemmas.
    add('stan_slice_zero_based','segment sub_col tail',
        '(n start count i : Nat) (hs : 1 ≤ start) (hc : start-1+count ≤ n) (hi : i < count) : start-1+i < n ∧ start-1+i+1 = start+i',
        'omega', 'Conversion of one-based contiguous slice coordinates to zero-based addresses.')
    add('empty_slice_at_end','segment tail',
        '(n start : Nat) (h : start = n+1) : start-1+0 ≤ n ∧ ¬ ∃ i : Nat, i < 0',
        'omega', 'Empty end slice is valid without dereferencing any index.')
    add('tail_last_address','tail',
        '(n count i : Nat) (hc : count ≤ n) (hi : i < count) : n-count+i < n ∧ n-count+i+count = n+i',
        'omega', 'Tail address and its inverse translation for an admitted length.')
    add('tail_nested','tail segment',
        '(n a b i : Nat) (ha : a ≤ n) (hb : b ≤ a) (hi : i < b) : n-a+(a-b+i) = n-b+i ∧ n-b+i < n',
        'omega', 'Composition of nested tail slices equals the direct shorter tail.')
    add('row_concat_address','append_row',
        '(m n cols i j : Nat) (hi : i < n) (hj : j < cols) : (m+i)*cols+j < (m+n)*cols ∧ (m+i)*cols+j = m*cols+(i*cols+j)',
        'constructor\n· have h := Nat.mul_le_mul_right cols (show m+i+1 ≤ m+n by omega)\n  rw [Nat.add_mul,one_mul] at h\n  omega\n· rw [Nat.add_mul]; omega',
        'Second row-block address is shifted by the first block element count.')
    add('row_concat_inverse','append_row',
        '(m n cols i j : Nat) (hi : i < n) (hj : j < cols) : m*cols ≤ (m+i)*cols+j ∧ (m+i)*cols+j-m*cols = i*cols+j',
        'rw [Nat.add_mul]; omega', 'The second concatenated row block decodes to its original address.')
    add('column_slice_disjoint','col sub_col',
        '(cols i j c d : Nat) (hc : c < cols) (hd : d < cols) (h : c ≠ d) : i*cols+c ≠ j*cols+d',
        'intro he\nby_cases hij : i=j\n· subst j; omega\n· rcases lt_or_gt_of_ne hij with hlt | hgt\n  · have hm := Nat.mul_le_mul_right cols (show i+1 ≤ j by omega)\n    rw [Nat.add_mul,one_mul] at hm\n    omega\n  · have hm := Nat.mul_le_mul_right cols (show j+1 ≤ i by omega)\n    rw [Nat.add_mul,one_mul] at hm\n    omega',
        'Different column coordinates never alias in a checked row-major matrix.')
    add('reshape_cardinality','to_matrix to_vector dims rows cols size',
        '(m n r c : Nat) (h : m*n = r*c) (i : Nat) : i < m*n ↔ i < r*c',
        'rw [h]', 'Reshaping preserves the set of valid flattened element addresses.')
    add('reshape_column_major_address','to_matrix to_vector',
        '(m n i j : Nat) (hi : i < m) (hj : j < n) : j*m+i < n*m',
        'have h := Nat.mul_le_mul_right m (show j+1 ≤ n by omega)\nrw [Nat.add_mul,one_mul] at h\nomega',
        'Stan column-major flattening maps every admitted matrix coordinate in bounds.')
    add('shape_rank3_cardinality','dims size rep_array',
        '(a b c : Nat) : (a*b)*c = a*(b*c)',
        'exact Nat.mul_assoc a b c', 'Shape regrouping preserves element count; machine overflow guards remain.')
    add('replication_address','rep_array rep_matrix rep_vector rep_row_vector',
        '(copies width block i : Nat) (hb : block < copies) (hi : i < width) : block*width+i < copies*width ∧ (block*width+i)%width = i',
        'constructor\n· have h := Nat.mul_le_mul_right width (show block+1 ≤ copies by omega)\n  rw [Nat.add_mul,one_mul] at h\n  omega\n· rw [Nat.add_mod]\n  simp [Nat.mul_mod, Nat.mod_eq_of_lt hi]',
        'Replicated blocks use disjoint flattened coordinates and recover their source coordinate.')
    # Pullbacks and ordered sums; statement covers arbitrary extents, not a few
    # fixed sizes. No claim of rounded reassociation.
    add('replication_pullback','rep_vector rep_row_vector rep_matrix rep_array',
        '{n : Nat} (x : ℝ) (w : Fin n → ℝ) : (∑ i, w i*x) = (∑ i,w i)*x',
        'rw [Finset.sum_mul]', 'Scalar replication transposed derivative accumulates every seed, including empty width.',REAL)
    add('diagonal_pullback','diag_matrix',
        '{n : Nat} (x : Fin n → ℝ) (w : Fin n → Fin n → ℝ) : (∑ i, ∑ j, w i j * (if i=j then x i else 0)) = ∑ i,w i i*x i',
        'apply Finset.sum_congr rfl\nintro i hi\nsimp [mul_ite]', 'Diagonal embedding transpose derivative extracts diagonal seeds.',REAL)
    add('prefix_sum_transpose','cumulative_sum',
        '{n : Nat} (x w : Fin n → ℝ) : (∑ i, w i*(∑ j, if j≤i then x j else 0)) = ∑ j, (∑ i, if j≤i then w i else 0)*x j',
        'simp only [Finset.mul_sum,Finset.sum_mul]\nrw [Finset.sum_comm]\napply Finset.sum_congr rfl\nintro j hj\napply Finset.sum_congr rfl\nintro i hi\nby_cases h : j≤i <;> simp [h]',
        'Exact cumulative-sum adjoint is the reverse suffix sum.',REAL)
    add('prefix_sum_difference','cumulative_sum',
        '(x : Nat → ℝ) (n : Nat) : (∑ i ∈ Finset.range (n+1),x i)-(∑ i ∈ Finset.range n,x i) = x n',
        'rw [Finset.sum_range_succ]; ring', 'Adjacent prefix difference recovers the next value; rounded cancellation separately bounded.',REAL)
    add('squared_norm_direction','dot_self',
        '{n : Nat} (x d : Fin n → ℝ) (t : ℝ) : (∑ i,(x i+t*d i)*(x i+t*d i)) = (∑ i,x i*x i)+2*t*(∑ i,x i*d i)+t*t*(∑ i,d i*d i)',
        'simp only [Finset.mul_sum,← Finset.sum_add_distrib]\napply Finset.sum_congr rfl\nintro i hi\nring', 'All-width exact quadratic expansion for squared norm, including zero extents.',REAL)
    add('squared_norm_hvp','dot_self',
        '{n : Nat} (x d : Fin n → ℝ) (i : Fin n) : HasDerivAt (fun t : ℝ => 2*(x i+t*d i)) (2*d i) 0',
        'have h : HasDerivAt (fun t : ℝ => x i+t*d i) (d i) 0 := by\n  simpa using (hasDerivAt_const (0:ℝ) (x i)).add ((hasDerivAt_id (0:ℝ)).mul_const (d i))\nexact h.const_mul 2', 'HVP is twice the direction on every admitted coordinate.',REAL)
    add('max_strict_local_gradient','max',
        '(f g : ℝ → ℝ) (x d : ℝ) (hf : HasDerivAt f d x) (hg : ContinuousAt g x) (h : g x < f x) : HasDerivAt (fun t => max (f t) (g t)) d x',
        'have he : ∀ᶠ t in nhds x, g t < f t := hg.eventually_lt hf.continuousAt h\napply hf.congr_of_eventuallyEq\nfilter_upwards [he] with t ht\nexact max_eq_left ht.le', 'Strictly separated maximum uses the selected branch derivative; ties remain separate.',REAL,defs='open Filter\nopen scoped Topology\n')
    add('min_strict_local_gradient','min',
        '(f g : ℝ → ℝ) (x d : ℝ) (hf : HasDerivAt f d x) (hg : ContinuousAt g x) (h : f x < g x) : HasDerivAt (fun t => min (f t) (g t)) d x',
        'have he : ∀ᶠ t in nhds x, f t < g t := hf.continuousAt.eventually_lt hg h\napply hf.congr_of_eventuallyEq\nfilter_upwards [he] with t ht\nexact min_eq_left ht.le', 'Strictly separated minimum uses the selected branch derivative; ties remain separate.',REAL,defs='open Filter\nopen scoped Topology\n')
    # Actual IEEE bit pattern/rounding cell foundations for constants. These are
    # not abstract declarations that assume the constant is correct.
    for tag,bits,sig in [('binary16',16,11),('bfloat16',16,8),('binary32',32,24),('binary64',64,53)]:
        # pi in [2,4): the spacing is exactly 2^(2-sig). Determine the nearest
        # lattice point using the independently known 20-decimal enclosure.
        step=Fraction(2)**(2-sig); mid=Fraction('3.141592653589793238465'); v=round(mid/step)*step
        lo=v-step/2; hi=v+step/2
        def q(r):return f'({r.numerator} : ℝ)/{r.denominator}'
        add('pi_'+tag+'_rounding_cell','pi',f': {q(lo)} < Real.pi ∧ Real.pi < {q(hi)}',
            'constructor\n· have h := Real.pi_gt_d20; norm_num at h ⊢; linarith\n· have h := Real.pi_lt_d20; norm_num at h ⊢; linarith',
            f'Pi lies strictly inside the nearest-even {tag} cell of {v}; decoding and actual provider binding separate.',
            'import Mathlib.Analysis.Real.Pi.Bounds\nimport Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.NormNum\n')
    add('negative_infinity_not_finite','negative_infinity',
        ': ¬ ((18442240474082181120 : Nat) % 9223372036854775808 < 9218868437227405312)',
        'decide', 'Binary64 negative-infinity raw word fails the finite-magnitude admission predicate; no coercion to real zero.')
    add('negative_infinity_not_nan_payload','negative_infinity',
        ': (18442240474082181120 : Nat) % 4503599627370496 = 0 ∧ 18442240474082181120 / 9223372036854775808 = 1',
        'decide', 'Negative infinity has zero fraction payload and sign bit one, distinguishing it from NaNs.')
    add('inverse_beta_scaled_residual','inv_inc_beta',
        '(a b target lowerSlope e : ℝ) (hs : 0 < lowerSlope) (h : lowerSlope*|a-b| ≤ |target|) (he : |target|≤e) : |a-b| ≤ e/lowerSlope',
        'apply (le_div_iff₀ hs).2\ncalc\n  |a-b|*lowerSlope = lowerSlope*|a-b| := mul_comm _ _\n  _ ≤ |target| := h\n  _ ≤ e := he', 'Residual-to-root error using certified lower density bound; requires actual inverse-beta bracketing and derivative bound.',REAL,scope='conditional_numerical_contract')
    # General numerical error budgets for gradient/HVP and graph paths. These
    # are explicit componentwise estimates, not the native error producer.
    add('gradient_contraction_error','',
        '{n : Nat} (g ghat d e : Fin n → ℝ) (h : ∀ i, |ghat i-g i|≤e i) : |(∑ i,ghat i*d i)-(∑ i,g i*d i)| ≤ ∑ i,e i*|d i|',
        'rw [← Finset.sum_sub_distrib]\ncalc\n  |∑ i,ghat i*d i-g i*d i| ≤ ∑ i,|ghat i*d i-g i*d i| := Finset.abs_sum_le_sum_abs _ _\n  _ ≤ ∑ i,e i*|d i| := by\n    apply Finset.sum_le_sum\n    intro i hi\n    rw [← sub_mul,abs_mul]\n    exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)',
        'Componentwise gradient bounds imply a directional derivative bound.',REAL,work=('shared:trace',))
    add('hvp_row_error','',
        '{n : Nat} (H Hhat : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (e : Fin n → Fin n → ℝ) (i : Fin n) (h : ∀ j, |Hhat i j-H i j|≤e i j) : |(∑ j,Hhat i j*v j)-(∑ j,H i j*v j)| ≤ ∑ j,e i j*|v j|',
        'rw [← Finset.sum_sub_distrib]\ncalc\n  |∑ j,Hhat i j*v j-H i j*v j| ≤ ∑ j,|Hhat i j*v j-H i j*v j| := Finset.abs_sum_le_sum_abs _ _\n  _ ≤ ∑ j,e i j*|v j| := by\n    apply Finset.sum_le_sum\n    intro j hj\n    rw [← sub_mul,abs_mul]\n    exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)',
        'Row-wise Hessian enclosures imply componentwise HVP bounds; direction exact.',REAL,work=('shared:trace','shared:provider'))
    add('precision_error_intersection','precision_selection numeric_cast',
        '(x a b lo hi e1 e2 : ℝ) (ha : |a-x|≤e1) (hb : |b-x|≤e2) (hl : lo=max (a-e1) (b-e2)) (hh : hi=min (a+e1) (b+e2)) : lo≤x ∧ x≤hi',
        'have h1 := abs_le.mp ha\nhave h2 := abs_le.mp hb\nsubst lo; subst hi\nconstructor\n· apply max_le <;> linarith\n· apply le_min <;> linarith',
        'Intersection of two independently sound approximation enclosures remains sound.',REAL,work=('shared:float-formats','shared:provider'))
    # Concrete one-dimensional error estimate for a Simpson panel; weights
    # positive, so componentwise sampled errors can be budgeted independently.
    add('simpson_sample_error','integrate_1d',
        '(a b c ah bh ch h ea eb ec : ℝ) (hh : 0≤h) (ha : |ah-a|≤ea) (hb : |bh-b|≤eb) (hc : |ch-c|≤ec) : |h*(ah+4*bh+ch)/6-h*(a+4*b+c)/6|≤h*(ea+4*eb+ec)/6',
        'have h1 := abs_le.mp ha\nhave h2 := abs_le.mp hb\nhave h3 := abs_le.mp hc\nhave hl : -(ea+4*eb+ec) ≤ (ah+4*bh+ch)-(a+4*b+c) := by linarith\nhave hu : (ah+4*bh+ch)-(a+4*b+c) ≤ ea+4*eb+ec := by linarith\nrw [show h*(ah+4*bh+ch)/6-h*(a+4*b+c)/6 = h/6*((ah+4*bh+ch)-(a+4*b+c)) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤h/6)]\ncalc\n  h/6*|ah+4*bh+ch-(a+4*b+c)| ≤ h/6*(ea+4*eb+ec) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) (by positivity)\n  _ = h*(ea+4*eb+ec)/6 := by ring',
        'Numerical sample error propagation of one Simpson panel; quadrature truncation remains separate.',REAL)
    (BASE/'l4-campaign-structure.json').write_text(json.dumps(dict(schema_version=1,batch_id='l4-campaign-structure',description='Structured, discrete and numerical reference obligations',problems=PROBLEMS),indent=2,ensure_ascii=False)+'\n')
    (BASE/'l4-campaign-structure-index.json').write_text(json.dumps(dict(schema_version=1,certification='exploratory_only',targets=INDEX),indent=2,ensure_ascii=False)+'\n')
    print(len(PROBLEMS),'new structural targets')

if __name__=='__main__':emit()
