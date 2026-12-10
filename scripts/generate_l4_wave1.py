#!/usr/bin/env python3
"""Generate the committed first L4 exploration wave from explicit specifications.

Only proof bodies are alternatives. Statements, imports and dependency edges
are fixed. This is not a certification generator and never modifies a lock.
"""
from pathlib import Path
import json
import textwrap

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'research/proof-batches/l4-wave1'
MANIFEST = ROOT / 'research/proof-batches/l4-wave1.json'
P = []
MODULES = {}
NAMES = {}
NS = 'AxiomADBatch.L4Wave1'


def clean(s):
    return textwrap.dedent(s).strip()


def problem(pid, statement, body, *, group, imports=(), deps=(), defs='', alternatives=(), native=False, timeout=180, opens='', note=''):
    module = 'Wave1' + ''.join(s.title() for s in pid.split('-'))
    name = pid.replace('-', '_')
    if pid in MODULES:
        raise ValueError(pid)
    files = list(dict.fromkeys([*imports, *(MODULES[d] for d in deps)]))
    template = '\n'.join('import ' + m for m in files) + '\n\n'
    template += f'/-! {group}: {note or pid}. Exploratory statement; not a native L4 certificate. -/\nnamespace {NS}\n'
    template += 'set_option autoImplicit false\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 8192\nset_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unnecessarySeqFocus false\nset_option linter.unusedVariables false\n'
    if opens:
        template += clean(opens) + '\n'
    if defs:
        template += '\n' + clean(defs) + '\n'
    template += '\n' + f'theorem {name} ' + clean(statement) + ' := by\n  {{PROOF}}\n\nend ' + NS + '\n'
    BASE.mkdir(parents=True, exist_ok=True)
    path = BASE / (module + '.lean.in')
    path.write_text(template, encoding='utf-8')
    record = {'id': pid, 'group': group, 'module': module, 'theorems': [NS + '.' + name],
              'template': str(path.relative_to(ROOT)), 'depends_on': list(deps), 'timeout_seconds': timeout,
              'candidates': [{'id': 'designed', 'tactics': clean(body)}] + [
                  {'id': 'alternative-' + str(i+1), 'tactics': clean(t)} for i,t in enumerate(alternatives)]}
    if native:
        record['support'] = 'rounded-graph'
    P.append(record)
    MODULES[pid] = module
    NAMES[pid] = name


NATIVE = ('NativeRoundedReverse',)
OPEN = '''
open AxiomADResearch
open Aeneas Aeneas.Std Result native_guards
open NativeBinary64Cells NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
open NativeRoundedEndpointProof NativeRoundedAddSub NativeRoundedMul NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
'''


def native(pid, statement, body, **kw):
    imports, opens = (('NativeBinary64Cells',), 'open AxiomADResearch Aeneas Aeneas.Std Result native_guards NativeBinary64Cells') if pid == 'parts-unique' else (NATIVE, OPEN)
    problem(pid, statement, body, group='151-native-admission', imports=imports, opens=opens,
            native=True, timeout=480, **kw)


native('parts-unique', '''(w : Nat) (a b : Option BinaryParts)
    (ha : partsPost w a) (hb : partsPost w b) : a = b''', '''
  cases a with
  | none => cases b <;> simp_all [partsPost]
  | some a =>
    cases b with
    | none => simp_all [partsPost]
    | some b =>
      simp only [partsPost] at ha hb
      have hn : a.negative = b.negative := ha.2.1.trans hb.2.1.symm
      have hc : a.coefficient = b.coefficient := UScalar.eq_of_val_eq (ha.2.2.1.trans hb.2.2.1.symm)
      have hp : a.power = b.power := UScalar.eq_of_val_eq (ha.2.2.2.trans hb.2.2.2.symm)
      cases a; cases b; simp_all
''', note='The independently specified binary64 decoder admits one exact parts record.')

native('nearest-unique', '''(x : ℝ) (k l : Nat)
    (hk : nearestExtended x k) (hl : nearestExtended x l) : k = l''', '''
  have ordered : ∀ a b : Nat, a < b → nearestExtended x a → nearestExtended x b → False := by
    intro a b hab ha hb
    have hAB : (indexMagnitude a : ℝ) < (indexMagnitude b : ℝ) := by exact_mod_cast index_strictMono hab
    have h₁ := (ha.2.2 b hb.2.1).1
    have h₂ := (hb.2.2 a ha.2.1).1
    have he : |x - (indexMagnitude a : ℝ)| = |x - (indexMagnitude b : ℝ)| := le_antisymm h₁ h₂
    have hevenA : a % 2 = 0 := by
      by_contra hn
      exact (ne_of_lt ((ha.2.2 b hb.2.1).2 (ne_of_gt hab) hn)) he
    have hevenB : b % 2 = 0 := by
      by_contra hn
      exact (ne_of_lt ((hb.2.2 a ha.2.1).2 (ne_of_lt hab) hn)) he.symm
    have hmid : a+1 < b := by omega
    have hm₁ : (indexMagnitude a : ℝ) < (indexMagnitude (a+1) : ℝ) := by exact_mod_cast index_strictMono (show a < a+1 by omega)
    have hm₂ : (indexMagnitude (a+1) : ℝ) < (indexMagnitude b : ℝ) := by exact_mod_cast index_strictMono hmid
    have hs : (x - (indexMagnitude a : ℝ))^2 = (x - (indexMagnitude b : ℝ))^2 := by
      rw [← sq_abs (x - (indexMagnitude a : ℝ)), ← sq_abs (x - (indexMagnitude b : ℝ)), he]
    have hfactor : ((indexMagnitude b : ℝ)-(indexMagnitude a : ℝ)) * (2*x-(indexMagnitude a : ℝ)-(indexMagnitude b : ℝ)) = 0 := by nlinarith only [hs]
    have hx : 2*x = (indexMagnitude a : ℝ)+(indexMagnitude b : ℝ) := by
      rcases mul_eq_zero.mp hfactor with h | h
      · linarith
      · linarith
    have hxa : 0 ≤ x - (indexMagnitude a : ℝ) := by linarith
    have hcloser : |x - (indexMagnitude (a+1) : ℝ)| < |x - (indexMagnitude a : ℝ)| := by
      rw [abs_of_nonneg hxa, abs_lt]
      constructor <;> linarith
    exact (not_lt_of_ge ((ha.2.2 (a+1) (by omega)).1)) hcloser
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (ordered k l h hk hl)
  · exact h
  · exact False.elim (ordered l k h hl hk)
''', deps=('parts-unique',), note='Global nearest-even magnitude selection including the virtual overflow neighbour.')

native('nearest-post-unique', '''(x : ℝ) (sign : Bool) (a b : Option U64)
    (ha : nearestPost x sign a) (hb : nearestPost x sign b) : a = b''', '''
  cases a with
  | none => exact False.elim ha
  | some a =>
    cases b with
    | none => exact False.elim hb
    | some b =>
      obtain ⟨k,hk,hka⟩ := ha
      obtain ⟨l,hl,hlb⟩ := hb
      have he := nearest_unique x k l hk hl
      subst l
      congr 1
      exact UScalar.eq_of_val_eq (hka.trans hlb.symm)
''', deps=('nearest-unique',), note='Unique signed rounding word, including signed zero and overflow.')

# Three binary operations share the same independent parts decomposition. The
# equality proofs retain their separate postconditions and their domain checks.
for pid, post in [('raw-mul-unique','mulPost'),('raw-div-unique','divPost'),('raw-add-unique','wideAddPost')]:
    tail = '''
        exact nearest_post_unique _ _ a b ha hb
''' if 'div' not in pid else '''
        by_cases hz : y.coefficient.val = 0
        · simp [hz] at ha hb
          exact ha.trans hb.symm
        · simp only [hz,ite_false] at ha hb
          exact nearest_post_unique _ _ a b ha hb
'''
    body = '''
      obtain ⟨x,hx,ha⟩ := ha
      obtain ⟨x',hx',hb⟩ := hb
      have ex := parts_unique u x x' hx hx'
      subst x'
      cases x with
      | none => exact ha.trans hb.symm
      | some x =>
        obtain ⟨y,hy,ha⟩ := ha
        obtain ⟨y',hy',hb⟩ := hb
        have ey := parts_unique v y y' hy hy'
        subst y'
        cases y with
        | none => exact ha.trans hb.symm
        | some y =>
''' + textwrap.indent(clean(tail),'          ')
    native(pid, f'''(u v : Nat) (a b : Option U64)
    (ha : {post} u v a) (hb : {post} u v b) : a = b''', body,
           deps=('parts-unique','nearest-post-unique'), note='Determinism of the independent mathematical word contract.')

native('raw-sqrt-unique', '''(u : Nat) (a b : Option U64)
    (ha : sqrtPost u a) (hb : sqrtPost u b) : a = b''', '''
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨y,hy,hb⟩ := hb
  have he := parts_unique u x y hx hy
  subst y
  cases x with
  | none => exact ha.trans hb.symm
  | some x =>
    by_cases h : x.negative = true ∧ x.coefficient.val ≠ 0
    · simp [h] at ha hb
      exact ha.trans hb.symm
    · simp only [h,ite_false] at ha hb
      exact nearest_post_unique _ _ a b ha hb
''', deps=('parts-unique','nearest-post-unique'))

native('raw-fma-unique', '''(u v w : Nat) (a b : Option U64)
    (ha : wideFmaPost u v w a) (hb : wideFmaPost u v w b) : a = b''', '''
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨x',hx',hb⟩ := hb
  have ex := parts_unique u x x' hx hx'
  subst x'
  cases x with
  | none => exact ha.trans hb.symm
  | some x =>
    obtain ⟨y,hy,ha⟩ := ha
    obtain ⟨y',hy',hb⟩ := hb
    have ey := parts_unique v y y' hy hy'
    subst y'
    cases y with
    | none => exact ha.trans hb.symm
    | some y =>
      obtain ⟨z,hz,ha⟩ := ha
      obtain ⟨z',hz',hb⟩ := hb
      have ez := parts_unique w z z' hz hz'
      subst z'
      cases z with
      | none => exact ha.trans hb.symm
      | some z =>
        obtain ⟨p,q,hpn,hpc,hpp,hqn,hqc,hqp,hra⟩ := ha
        obtain ⟨p',q',hpn',hpc',hpp',hqn',hqc',hqp',hrb⟩ := hb
        have ep : p = p' := by
          have hn := hpn.trans hpn'.symm
          have hc : p.coefficient = p'.coefficient := UScalar.eq_of_val_eq (hpc.trans hpc'.symm)
          have hp : p.power = p'.power := UScalar.eq_of_val_eq (hpp.trans hpp'.symm)
          cases p; cases p'; simp_all
        have eq : q = q' := by
          have hn := hqn.trans hqn'.symm
          have hc := hqc.trans hqc'.symm
          have hp : q.power = q'.power := UScalar.eq_of_val_eq (hqp.trans hqp'.symm)
          cases q; cases q'; simp_all
        subst p'; subst q'
        exact nearest_post_unique _ _ a b hra hrb
''', deps=('parts-unique','nearest-post-unique'), note='Deterministic exact fused target; product and addend decompositions cannot vary.')

native('reference-selection', '''{α : Type} (P : Option α → Prop) (a : Option α)
    (h : P a) (hu : ∀ b c, P b → P c → b = c) : a = selectPolicy P''', '''
  unfold selectPolicy
  rw [dif_pos (show ∃ r, P r from ⟨a,h⟩)]
  exact hu a _ h (Classical.choose_spec ⟨a,h⟩)
''', deps=('parts-unique',), defs='''
/-- Pure reference obtained from the independently specified unique result.
    No native execution is used in this definition. -/
noncomputable def selectPolicy {α : Type} (P : Option α → Prop) : Option α := by
  classical
  exact if h : ∃ r, P r then Classical.choose h else none
''', note='Select a mathematical result from its independent functional relation.')

# Direct correspondence to the actual extracted primitive, not just its pure
# mathematical postcondition. Subtraction is the exact sign-flip add policy.
raw = [
 ('add','wide_rounded_arithmetic.wide_add_words','wideAddPost','raw-add-unique','wide_add_words_spec',2),
 ('sub','wide_rounded_arithmetic.wide_sub_words','wideAddPost','raw-add-unique','wide_sub_words_spec',2),
 ('mul','rounded_arithmetic.rounded_mul_words','mulPost','raw-mul-unique','rounded_mul_words_spec',2),
 ('div','rounded_arithmetic.rounded_div_words','divPost','raw-div-unique','rounded_div_words_spec',2),
 ('sqrt','rounded_arithmetic.rounded_sqrt_words','sqrtPost','raw-sqrt-unique','rounded_sqrt_words_spec',1),
 ('fma','wide_rounded_arithmetic.wide_fma_words','wideFmaPost','raw-fma-unique','wide_fma_words_spec',3),
]
for op, call, post, dep, spec, arity in raw:
    vs = ['a','b','c'][:arity]
    args = ' '.join(vs)
    postargs = ' '.join(v+'.val' for v in vs)
    if op=='sub':
        postargs='a.val (NativeNegateWord.flipped b.val)'
    native('word-'+op+'-policy',f'''({args} : U64) : {call} {args} ⦃ r => r = ref_{op} {args} ⦄''',f'''
  apply WP.spec_mono ({spec} {args})
  intro r hr
  exact reference_selection _ r hr ({NAMES[dep]} {postargs})
''',deps=(dep,'reference-selection'),defs=f'noncomputable def ref_{op} ({args} : U64) : Option U64 := selectPolicy ({post} {postargs})', note='Equality to the independent raw-word policy, including all rejection paths.')

native('finite-word-policy', '''(w : U64) : rounded_ssa.finite w ⦃ r => r = finiteRef w ⦄''', '''
  exact finite_spec w
''',deps=('reference-selection',),defs='''
def finiteRef (w : U64) : Option U64 := if RoundedWordOrder.finite w.bv then some w else none
''')

native('endpoint-policy', '''(a b : U64) (divide : Bool) : rounded_ssa.endpoint a b divide ⦃ r => r = endpointRef a b divide ⦄''','''
  cases divide with
  | false =>
    unfold rounded_ssa.endpoint endpointRef
    simp only [Bool.false_eq_true,ite_false]
    apply WP.spec_bind (word_mul_policy a b)
    intro r hr
    rw [← hr]
    cases r with
    | none => simp [WP.spec_ok]
    | some w => exact finite_word_policy w
  | true =>
    unfold rounded_ssa.endpoint endpointRef
    simp only [ite_true]
    apply WP.spec_bind (word_div_policy a b)
    intro r hr
    rw [← hr]
    cases r with
    | none => simp [WP.spec_ok]
    | some w => exact finite_word_policy w
''',deps=('word-mul-policy','word-div-policy','finite-word-policy'),defs='''
noncomputable def endpointRef (a b : U64) (divide : Bool) : Option U64 :=
  (if divide then ref_div a b else ref_mul a b).bind finiteRef
''')

native('fma-endpoint-policy','''(a b c : U64) : rounded_ssa.fma_endpoint a b c ⦃ r => r = fmaEndpointRef a b c ⦄''','''
  unfold rounded_ssa.fma_endpoint fmaEndpointRef
  apply WP.spec_bind (word_fma_policy a b c)
  intro r hr
  rw [← hr]
  cases r with
  | none => simp [WP.spec_ok]
  | some w => exact finite_word_policy w
''',deps=('word-fma-policy','finite-word-policy'),defs='''
noncomputable def fmaEndpointRef (a b c : U64) : Option U64 := (ref_fma a b c).bind finiteRef
''')

native('bounds-policy','''(e l u : U64) : rounded_ssa.BoundedWord.bounds e l u ⦃ r => r = boundsRef e l u ⦄''','''
  unfold rounded_ssa.BoundedWord.bounds boundsRef
  apply WP.spec_bind (finite_spec e)
  intro o ho
  subst o
  by_cases he : RoundedWordOrder.finite e.bv
  · simp only [he,not_true_eq_false,ite_false,ite_true]
    dsimp only
    apply WP.spec_bind (down_spec l)
    intro dl hd
    cases dl with
    | none => simp [WP.spec_ok, ← hd]
    | some lo =>
      dsimp only
      apply WP.spec_bind (min_spec lo e)
      intro lb hlb
      apply WP.spec_bind (up_spec u)
      intro du hu
      cases du with
      | none => simp [WP.spec_ok, ← hu, ← hd]
      | some hi =>
        dsimp only
        apply WP.spec_bind (max_spec hi e)
        intro ub hub
        apply (WP.spec_ok _).mpr
        simp only [← hd,← hu,Option.map_some,Option.bind_some]
        have elo : fromIndex lo.val = lo := by cases lo; simp [fromIndex,fromWord,UScalar.val]
        have ehi : fromIndex hi.val = hi := by cases hi; simp [fromIndex,fromWord,UScalar.val]
        rw [elo,ehi]
        have elb : lb = fromWord (minWord lo.bv e.bv) := by cases lb; simp_all [fromWord]
        have eub : ub = fromWord (maxWord hi.bv e.bv) := by cases ub; simp_all [fromWord]
        rw [elb,eub]
  · simp [he,WP.spec_ok]
''',deps=('finite-word-policy',),defs='''
open RoundedWordOrder (downIndex upIndex minWord maxWord)
/-- The selected words are reconstructed from the independent raw-word order. -/
def fromWord (w : BitVec 64) : U64 := ⟨w⟩
def fromIndex (n : Nat) : U64 := fromWord (BitVec.ofNat 64 n)
noncomputable def boundsRef (e l u : U64) : Option rounded_ssa.BoundedWord := do
  if ¬ RoundedWordOrder.finite e.bv then none else
    let lo ← (downIndex l.val).map fromIndex
    let hi ← (upIndex u.val).map fromIndex
    some {estimate := e, lower := fromWord (minWord lo.bv e.bv), upper := fromWord (maxWord hi.bv e.bv)}
''', note='Exact constructor result, including outward-extreme rejection; stronger than successful enclosure alone.',alternatives=('unfold rounded_ssa.BoundedWord.bounds boundsRef\nrepeat (first | split | simp_all [WP.spec_ok])',))

# The actual interval operation chain is generated from independently listed
# operands and its reference. Success/failure is equality, not merely soundness.
for op, pairs in [('add',[('estimate','estimate'),('lower','lower'),('upper','upper')]),('sub',[('estimate','estimate'),('lower','upper'),('upper','lower')])]:
    defs=f'''noncomputable def interval_{op} (a b : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord := do\n  let e ← ref_{op} a.{pairs[0][0]} b.{pairs[0][1]}\n  let l ← ref_{op} a.{pairs[1][0]} b.{pairs[1][1]}\n  let u ← ref_{op} a.{pairs[2][0]} b.{pairs[2][1]}\n  boundsRef e l u'''
    body=f'unfold rounded_ssa.BoundedWord.{op} interval_{op}\n'
    indent=''
    for i, (a,b) in enumerate(pairs):
        body+=indent+f'apply WP.spec_bind (word_{op}_policy a.{a} b.{b})\n'+indent+f'intro r{i} h{i}\n'+indent+f'rw [← h{i}]\n'+indent+f'cases r{i} with\n'+indent+'| none => simp [WP.spec_ok]\n'+indent+f'| some w{i} =>\n'
        indent+='  '
    body+=indent+'exact bounds_policy w0 w1 w2'
    native('interval-'+op+'-policy',f'''(a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.{op} a b ⦃ r => r = interval_{op} a b ⦄''',body,deps=('bounds-policy','word-'+op+'-policy'),defs=defs)

# Additional domain facts bind directly to the reference guard and the native
# implementation's existing complete rank contract.
native('division-zero-policy','''(b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.contains_zero b ⦃ r =>
    r = true ↔ RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv ⦄''','''
  simpa [NativeRoundedBoundsProof.containsRank] using NativeRoundedBoundsProof.contains_zero_complete b
''',deps=('parts-unique',),note='Both encodings of zero participate in the division admission rule.')
native('sqrt-domain-policy','''(b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.positive b ⦃ r => r = true ↔ 0 < RoundedWordOrder.rank b.lower.bv ⦄''','''
  exact NativeRoundedBoundsProof.positive_complete b
''',deps=('parts-unique',),note='Strict positivity policy (not just nonnegative nominal value).')

# More native policy tasks will use the complete interval policies and graph
# admission, rather than counting repeated instantiations of existing lemmas.

# Exact selection and padding, using independent orderKey (not the native
# implementation). The same explicit tree is shared by the two hull policies.
native('min-word-policy','''(a b : U64) : rounded_ssa.min_word a b ⦃ r => r = minRef a b ⦄''','''
  apply WP.spec_mono (min_spec a b)
  intro r h
  cases r
  simp_all [minRef,fromWord]
''',deps=('bounds-policy',),defs='''
def minRef (a b : U64) : U64 := fromWord (RoundedWordOrder.minWord a.bv b.bv)
''')
native('max-word-policy','''(a b : U64) : rounded_ssa.max_word a b ⦃ r => r = maxRef a b ⦄''','''
  apply WP.spec_mono (max_spec a b)
  intro r h
  cases r
  simp_all [maxRef,fromWord]
''',deps=('bounds-policy',),defs='''
def maxRef (a b : U64) : U64 := fromWord (RoundedWordOrder.maxWord a.bv b.bv)
''')


def option_chain(steps, end, *, prefix='', normal=()):
    """Produce explicit bind-elimination proof candidates for a fixed chain.

    Tuple (variable, theorem application, optional) records each actual
    extracted call. Non-optional results are substituted, optional failures
    must prove reference rejection rather than a vacuous postcondition.
    """
    lines=prefix.splitlines()
    indent=''
    for i,(name,call,optional) in enumerate(steps):
        lines.extend([indent+'try dsimp only', indent+f'apply WP.spec_bind ({call})',
                      indent+f'intro r{i} h{i}'])
        if optional:
            lines.extend([indent+f'rw [← h{i}]', indent+f'cases r{i} with',
                          indent+'| none => simp [WP.spec_ok]',indent+f'| some {name} =>'])
            indent+='  '
        else:
            lines.append(indent+f'subst r{i}')
    lines.append(indent+'try dsimp only')
    lines.extend(indent+s for s in end.splitlines())
    return '\n'.join(lines)


def extrema(names, mode):
    """Explicit balanced corner tree preserving raw signed-zero tie breaking."""
    if len(names)==1:
        return [],names[0]
    h=len(names)//2
    a,left=extrema(names[:h],mode)
    b,right=extrema(names[h:],mode)
    name=mode+'_'+names[0]+'_'+names[-1]
    return a+b+[(name,mode+'Ref '+left+' '+right,mode+'_word_policy '+left+' '+right)],name

for op,fields,params,endpoint,policy,extdep in [
    ('hull', [('estimate','estimate')]+[(a,b) for a in ('lower','upper') for b in ('lower','upper')],
     '(a b : rounded_ssa.BoundedWord) (divide : Bool)','endpointRef','endpoint_policy','endpoint-policy'),
    ('fma', [('estimate','estimate','estimate')]+[(a,b,c) for a in ('lower','upper') for b in ('lower','upper') for c in ('lower','upper')],
     '(a b c : rounded_ssa.BoundedWord)','fmaEndpointRef','fma_endpoint_policy','fma-endpoint-policy'),
]:
    opcall='binary_hull' if op=='hull' else 'fma'
    args='a b divide' if op=='hull' else 'a b c'
    names=['e']+['w'+str(i) for i in range(len(fields)-1)]
    arglist=[' '.join(v+'.'+f for v,f in zip('abc',t)) + (' divide' if op=='hull' else '') for t in fields]
    defs=f'noncomputable def interval_{op} {params} : Option rounded_ssa.BoundedWord := do\n'
    defs+='\n'.join(f'  let {n} ← {endpoint} {a}' for n,a in zip(names,arglist))+'\n'
    mins,lo=extrema(names[1:],'min'); maxs,hi=extrema(names[1:],'max')
    # Use pure nested balanced extrema rather than interchanging their order.
    defs+='\n'.join(f'  let {n} := {v}' for n,v,_ in mins+maxs)+f'\n  boundsRef e {lo} {hi}'
    # In the tactic proof nonoptional calls are instantiated with the pure
    # expression returned by the previously verified native selector.
    steps=[(n,policy+' '+a,True) for n,a in zip(names,arglist)]
    end=[]
    expr={n:n for n in names}
    for n,v,t in mins+maxs:
        op0,l,r=v.split()
        left,right=expr[l],expr[r]
        end.extend([f'apply WP.spec_bind ({op0.replace("Ref", "_word_policy")} {left} {right})',f'intro z hz','subst z','try dsimp only'])
        expr[n]='('+op0+' '+left+' '+right+')'
    end.append(f'exact bounds_policy e {expr[lo]} {expr[hi]}')
    native('interval-'+op+'-policy',f'''{params} : rounded_ssa.BoundedWord.{opcall} {args} ⦃ r => r = interval_{op} {args} ⦄''',
           option_chain(steps,'\n'.join(end),prefix=f'unfold rounded_ssa.BoundedWord.{opcall} interval_{op}'),
           deps=(extdep,'bounds-policy','min-word-policy','max-word-policy'),defs=defs,
           note='Complete ordered corner selection, overflow gate and padding for the actual extracted hull.')

native('interval-mul-policy','''(a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.mul a b ⦃ r => r = interval_mul a b ⦄''','''
  exact interval_hull_policy a b false
''',deps=('interval-hull-policy',),defs='''
noncomputable def interval_mul (a b : rounded_ssa.BoundedWord) := interval_hull a b false
''')

native('interval-div-policy','''(a b : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.div a b ⦃ r => r = interval_div a b ⦄''','''
  unfold rounded_ssa.BoundedWord.div interval_div
  apply WP.spec_bind (division_zero_policy b)
  intro r hr
  cases r with
  | false =>
    have h : ¬ (RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv) := by simpa using hr
    simp only [h,ite_false,Bool.false_eq_true]
    exact interval_hull_policy a b true
  | true =>
    have h : RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv := hr.mp rfl
    simp [h,WP.spec_ok]
''',deps=('interval-hull-policy','division-zero-policy'),defs='''
noncomputable def interval_div (a b : rounded_ssa.BoundedWord) :=
  if RoundedWordOrder.rank b.lower.bv ≤ 0 ∧ 0 ≤ RoundedWordOrder.rank b.upper.bv then none else interval_hull a b true
''')

native('interval-sqrt-policy','''(a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.sqrt a ⦃ r => r = interval_sqrt a ⦄''','''
  unfold rounded_ssa.BoundedWord.sqrt interval_sqrt
  apply WP.spec_bind (sqrt_domain_policy a)
  intro r hr
  cases r with
  | false =>
    have h : ¬ 0 < RoundedWordOrder.rank a.lower.bv := by simpa using hr
    simp [h,WP.spec_ok]
  | true =>
    have h : 0 < RoundedWordOrder.rank a.lower.bv := hr.mp rfl
    simp only [h,ite_true]
'''+textwrap.indent(option_chain([('e','word_sqrt_policy a.estimate',True),('l','word_sqrt_policy a.lower',True),('u','word_sqrt_policy a.upper',True)],'exact bounds_policy e l u'),'    '),
    deps=('bounds-policy','word-sqrt-policy','sqrt-domain-policy'),defs='''
noncomputable def interval_sqrt (a : rounded_ssa.BoundedWord) : Option rounded_ssa.BoundedWord :=
  if 0 < RoundedWordOrder.rank a.lower.bv then do
    let e ← ref_sqrt a.estimate
    let l ← ref_sqrt a.lower
    let u ← ref_sqrt a.upper
    boundsRef e l u
  else none
''')

native('neg-word-policy','''(a : U64) : negate_word a ⦃ r => r = negWordRef a ⦄''','''
  apply WP.spec_mono (NativeNegateWord.negate_word_spec a)
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr]
  unfold negWordRef fromIndex fromWord
  change NativeNegateWord.flipped a.val = (BitVec.ofNat 64 (NativeNegateWord.flipped a.val)).toNat
  have h := a.hBounds
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt]
  unfold NativeNegateWord.flipped NativeNegateWord.sign
  split <;> omega
''',deps=('bounds-policy',),defs='''
def negWordRef (a : U64) := fromIndex (NativeNegateWord.flipped a.val)
''')

native('interval-neg-policy','''(a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord.neg a ⦃ r => r = interval_neg a ⦄''','''
  unfold rounded_ssa.BoundedWord.neg interval_neg
  apply WP.spec_bind (neg_word_policy a.estimate)
  intro e he; subst e
  apply WP.spec_bind (neg_word_policy a.upper)
  intro u hu; subst u
  apply WP.spec_bind (neg_word_policy a.lower)
  intro l hl; subst l
  simp [WP.spec_ok]
''',deps=('neg-word-policy',),defs='''
def interval_neg (a : rounded_ssa.BoundedWord) : rounded_ssa.BoundedWord :=
  {estimate := negWordRef a.estimate, lower := negWordRef a.upper, upper := negWordRef a.lower}
''')

native('pair-add-policy','''(a b : Pair) : rounded_ssa.pair_add a b ⦃ r => r = pairAddRef a b ⦄''',
       option_chain([('v','interval_add_policy a.1 b.1',True),('d','interval_add_policy a.2 b.2',True)],'simp [WP.spec_ok]',prefix='rcases a with ⟨av,ad⟩\nrcases b with ⟨bv,bd⟩\nunfold rounded_ssa.pair_add pairAddRef\n').replace('a.1 b.1','av bv').replace('a.2 b.2','ad bd'),
       deps=('interval-add-policy',),defs='''
noncomputable def pairAddRef (a b : Pair) : Option Pair := do
  let v ← interval_add a.1 b.1
  let d ← interval_add a.2 b.2
  some (v,d)
''')
native('pair-mul-policy','''(a b : Pair) : rounded_ssa.pair_mul a b ⦃ r => r = pairMulRef a b ⦄''',
       option_chain([('v','interval_mul_policy av bv',True),('da','interval_mul_policy ad bv',True),('db','interval_mul_policy av bd',True),('d','interval_add_policy da db',True)],'simp [WP.spec_ok]',prefix='rcases a with ⟨av,ad⟩\nrcases b with ⟨bv,bd⟩\nunfold rounded_ssa.pair_mul pairMulRef'),
       deps=('interval-mul-policy','interval-add-policy'),defs='''
noncomputable def pairMulRef (a b : Pair) : Option Pair := do
  let v ← interval_mul a.1 b.1
  let da ← interval_mul a.2 b.1
  let db ← interval_mul a.1 b.2
  let d ← interval_add da db
  some (v,d)
''')

native('get-policy','''(tr : Slice Pair) (i : Usize) : rounded_ssa.get tr i ⦃ r => r = getRef tr i ⦄''','''
  unfold rounded_ssa.get getRef
  try dsimp only
  split
  next hi =>
    have hb : i.val < tr.val.length := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec tr i hb)
    intro p hp
    subst p
    simp [WP.spec_ok,hb]
  next hi =>
    have hb : ¬ i.val < tr.val.length := by scalar_tac
    simp [WP.spec_ok,hb]
''',deps=('parts-unique',),defs='''
def getRef (tr : Slice Pair) (i : Usize) : Option Pair := tr.val[i.val]?
''')

# Local per-op acceptance reference. Distinct problem statements preserve all
# repeated edges and the actual sequence of possible interval failures.
# Full local/forward/reverse integration is tracked separately in the L4 plan.
local_defs='''
def literal (w : U64) : rounded_ssa.BoundedWord := {estimate:=w,lower:=w,upper:=w}
def oneRef := literal rounded_ssa.ONE
def twoRef := literal rounded_ssa.TWO
def halfRef := literal rounded_ssa.HALF
def zeroRef := literal 0#u64
def unaryRef (i : Usize) (p g : Pair) : rounded_ssa.Local :=
  {pair:=p,edges:={first:={target:=i,coefficient:=g},second:=none,third:=none}}
def binaryRef (l r : Usize) (p g h : Pair) : rounded_ssa.Local :=
  {pair:=p,edges:={first:={target:=l,coefficient:=g},second:=some {target:=r,coefficient:=h},third:=none}}
'''
native('constant-policy','''(w : U64) : rounded_ssa.constant w ⦃ r => r = literal w ⦄''','''
  simp [rounded_ssa.constant,literal,WP.spec_ok]
''',deps=('parts-unique',),defs=local_defs)

# The generic bind proof candidate uses the exact per-operation policies; an
# alternative proof uses the same fixed statements and explicit simplification.
localspecs=[
 ('add','Add','l r', [('a','getRef tr l'),('b','getRef tr r'),('p','pairAddRef a b')], 'binaryRef l r p (oneRef,zeroRef) (oneRef,zeroRef)', ('pair-add-policy',)),
 ('sub','Sub','l r', [('a','getRef tr l'),('b','getRef tr r'),('v','interval_sub a.1 b.1'),('d','interval_sub a.2 b.2')], 'binaryRef l r (v,d) (oneRef,zeroRef) (interval_neg oneRef,zeroRef)', ('interval-sub-policy','interval-neg-policy')),
 ('mul','Mul','l r', [('a','getRef tr l'),('b','getRef tr r'),('p','pairMulRef a b')], 'binaryRef l r p b a', ('pair-mul-policy',)),
 ('neg','Neg','i', [('a','getRef tr i')], 'unaryRef i (interval_neg a.1,interval_neg a.2) (interval_neg oneRef,zeroRef)', ('interval-neg-policy',)),
 ('square','Square','i',[('a','getRef tr i'),('g','interval_mul twoRef a.1'),('v','interval_mul a.1 a.1'),('d','interval_mul g a.2'),('dg','interval_mul twoRef a.2')], 'unaryRef i (v,d) (g,dg)', ('interval-mul-policy',)),
 ('reciprocal','Reciprocal','i',[('a','getRef tr i'),('q','interval_div oneRef a.1'),('g0','interval_mul q q'),('q2','interval_mul twoRef q'),('q3','interval_mul q2 q'),('q4','interval_mul q3 q'),('dg','interval_mul q4 a.2'),('d','interval_mul (interval_neg g0) a.2')], 'unaryRef i (q,d) (interval_neg g0,dg)', ('interval-div-policy','interval-mul-policy','interval-neg-policy')),
 ('div','Div','l r',[('a','getRef tr l'),('b','getRef tr r'),('q','interval_div a.1 b.1'),('ga','interval_div oneRef b.1'),('g0','interval_mul q ga'),('da','interval_mul ga a.2'),('db','interval_mul (interval_neg g0) b.2'),('dq','interval_add da db'),('ga2','interval_mul ga ga'),('dga0','interval_mul ga2 b.2'),('dgb1','interval_mul dq ga'),('dgb2','interval_mul q (interval_neg dga0)'),('dgb0','interval_add dgb1 dgb2')], 'binaryRef l r (q,dq) (ga,interval_neg dga0) (interval_neg g0,interval_neg dgb0)', ('interval-div-policy','interval-mul-policy','interval-neg-policy','interval-add-policy')),
 ('sqrt','Sqrt','i',[('a','getRef tr i'),('q','interval_sqrt a.1'),('g','interval_div halfRef q'),('dq','interval_mul g a.2'),('v','interval_mul g dq'),('dg0','interval_div v q')], 'unaryRef i (q,dq) (g,interval_neg dg0)', ('interval-sqrt-policy','interval-div-policy','interval-mul-policy','interval-neg-policy')),
 ('fma','Fma','l r t',[('a','getRef tr l'),('b','getRef tr r'),('c','getRef tr t'),('v','interval_fma a.1 b.1 c.1'),('d1','interval_mul a.2 b.1'),('d2','interval_mul a.1 b.2'),('d3','interval_add d1 d2'),('d','interval_add d3 c.2')], '{pair := (v,d), edges := {first := {target:=l,coefficient:=b}, second := some {target:=r,coefficient:=a}, third := some {target:=t,coefficient:=(oneRef,zeroRef)}}}', ('interval-fma-policy','interval-add-policy','interval-mul-policy')),
]
for op,ctor,indices,steps,ret,deps in localspecs:
    defs=f'noncomputable def local_{op} (tr : Slice Pair) ({indices} : Usize) : Option rounded_ssa.Local := do\n'
    defs+='\n'.join('  let '+n+' ← '+v for n,v in steps)+'\n  some ('+ret+')'
    pnames=['get_policy','constant_policy',*[NAMES[d] for d in deps]]
    refnames=['literal','oneRef','twoRef','halfRef','zeroRef','unaryRef','binaryRef']
    # After the known total constant calls, automate the same WP bind and
    # Option branch steps used manually in R148. A failure remains a recorded
    # candidate failure, never an assumption or a weakened statement.
    tactics=f'''unfold rounded_ssa.local local_{op}
  simp only [rounded_ssa.constant, bind_tc_ok, bind_ok]
  simp only [{', '.join(refnames)}]
  repeat (first
    | progress dsimp only
    | apply WP.spec_bind get_policy
    | apply WP.spec_bind constant_policy
'''
    for d in deps:
        tactics+=f'    | apply WP.spec_bind {NAMES[d]}\n'
    tactics+='''    | (intro r hr; rw [← hr]; cases r <;> simp only [Option.bind_none,Option.bind_some,WP.spec_ok])
    | (intro r hr; subst r)
    | (apply (WP.spec_ok _).mpr; rfl)
    | rfl)
  all_goals simp_all [rounded_ssa.unary,rounded_ssa.binary,WP.spec_ok]
'''
    native('local-'+op+'-policy',f'''(tr : Slice Pair) ({indices} : Usize) : rounded_ssa.local tr (exact_ssa_extended.Instruction.{ctor} {indices}) ⦃ r => r = local_{op} tr {indices} ⦄''',tactics,
           deps=('get-policy','constant-policy',*deps),defs=defs,note='Exact ordered local jet admission and output; no successful-only premise.')

# Round 151's integration is a deliberately difficult problem, not an already
# proved wrapper. Its independent reference dispatch imports every branch.
all_loc=tuple('local-'+x[0]+'-policy' for x in localspecs)
defs='noncomputable def localRef (tr : Slice Pair) (n : exact_ssa_extended.Instruction) : Option rounded_ssa.Local :=\n  match n with\n'
for op,ctor,inds,*_ in localspecs:
    defs+=f'  | .{ctor} {inds} => local_{op} tr {inds}\n'
native('local-dispatch-policy','''(tr : Slice Pair) (n : exact_ssa_extended.Instruction) : rounded_ssa.local tr n ⦃ r => r = localRef tr n ⦄''',
       'cases n <;> simp only [localRef] <;> first\n'+ '\n'.join('  | apply '+NAMES[d] for d in all_loc),
       deps=all_loc,defs=defs,note='Every local native opcode agrees with its independent complete policy, not only its successful enclosure.')

# Quantitative reference lemmas for the planned rounded structured executor.
# These are obligations for its specification, not evidence about the native
# machine implementation. Keep independent groups on independent runners.
REAL = ('Mathlib.Basic.Real.Basic', 'Mathlib.Tactic.Ring', 'Mathlib.Tactic.Linarith',
        'Mathlib.Tactic.Positivity', 'Mathlib.Tactic.FieldSimp')
SUM = (*REAL, 'Mathlib.Algebra.BigOperators.Ring.Finset', 'Mathlib.Algebra.Order.BigOperators.Group.Finset')


def math(pid, statement, body, *, group, imports=REAL, deps=(), defs='', alternatives=(), note=''):
    problem(pid, statement, body, group=group, imports=imports, deps=deps, defs=defs,
            alternatives=alternatives, opens='open scoped BigOperators', note=note)


# Error propagation: budgets in exact real arithmetic (not FP computations).
G = '152-rounded-contraction-error'
def err(pid, statement, body, **kw):
    math(pid, statement, body, group=G, **kw)

err('error-add', '(a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) : |(a+b)-(x+y)| ≤ ea+eb', '''
  rw [show (a+b)-(x+y) = (a-x)+(b-y) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)
''')
err('error-sub', '(a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) : |(a-b)-(x-y)| ≤ ea+eb', '''
  rw [show (a-b)-(x-y) = (a-x)+(-(b-y)) by ring]
  exact (abs_add_le ..).trans (by simpa using add_le_add ha hb)
''')
err('error-mul', '''(a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) :
  |a*b-x*y| ≤ |a|*eb+|y|*ea''', '''
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  calc
    _ ≤ |a*(b-y)|+|(a-x)*y| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
''')
err('error-square', '(a x e : ℝ) (h : |a-x| ≤ e) : |a*a-x*x| ≤ (|a|+|x|)*e', '''
  have h' := error_mul a a x x e e h h
  simpa only [add_mul] using h'
''',deps=('error-mul',))
err('error-fma', '''(a b c x y z ea eb ec : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) (hc : |c-z| ≤ ec) :
 |(a*b+c)-(x*y+z)| ≤ |a|*eb+|y|*ea+ec''', '''
  exact error_add (a*b) c (x*y) z _ ec (error_mul a b x y ea eb ha hb) hc
''', deps=('error-mul','error-add'))
err('error-round-compose', '''(rounded estimate truth er et : ℝ) (hr : |rounded-estimate| ≤ er) (ht : |estimate-truth| ≤ et) :
 |rounded-truth| ≤ er+et''', '''
  rw [show rounded-truth = (rounded-estimate)+(estimate-truth) by ring]
  exact (abs_add_le ..).trans (add_le_add hr ht)
''')
err('error-rounded-mul', '''(out a b x y er ea eb : ℝ) (hr : |out-a*b| ≤ er) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) :
 |out-x*y| ≤ er+(|a|*eb+|y|*ea)''', '''
  exact error_round_compose out (a*b) (x*y) er _ hr (error_mul a b x y ea eb ha hb)
''',deps=('error-round-compose','error-mul'))
err('error-rounded-fma', '''(out a b c x y z er ea eb ec : ℝ) (hr : |out-(a*b+c)| ≤ er) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) (hc : |c-z| ≤ ec) :
 |out-(x*y+z)| ≤ er+(|a|*eb+|y|*ea+ec)''', '''
  exact error_round_compose out (a*b+c) (x*y+z) er _ hr (error_fma a b c x y z ea eb ec ha hb hc)
''',deps=('error-round-compose','error-fma'))
err('error-finite-sum', '''{n : ℕ} (a x e : Fin n → ℝ) (h : ∀ i, |a i-x i| ≤ e i) :
 |(∑ i, a i)-(∑ i, x i)| ≤ ∑ i, e i''', '''
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))
''',imports=SUM,alternatives=('rw [← Finset.sum_sub_distrib]\nexact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => h i)',))
err('error-dot-products', '''{n : ℕ} (p a b x y er ea eb : Fin n → ℝ)
 (hr : ∀ i, |p i-a i*b i| ≤ er i) (ha : ∀ i, |a i-x i| ≤ ea i) (hb : ∀ i, |b i-y i| ≤ eb i) :
 |(∑ i, p i)-(∑ i, x i*y i)| ≤ ∑ i, (er i+(|a i|*eb i+|y i|*ea i))''', '''
  apply error_finite_sum
  intro i
  exact error_rounded_mul (p i) (a i) (b i) (x i) (y i) (er i) (ea i) (eb i) (hr i) (ha i) (hb i)
''',imports=SUM,deps=('error-finite-sum','error-rounded-mul'))
err('error-dot-reduction', '''{n : ℕ} (out : ℝ) (p a b x y er ea eb : Fin n → ℝ) (es : ℝ)
 (hs : |out-(∑ i, p i)| ≤ es) (hr : ∀ i, |p i-a i*b i| ≤ er i)
 (ha : ∀ i, |a i-x i| ≤ ea i) (hb : ∀ i, |b i-y i| ≤ eb i) :
 |out-(∑ i, x i*y i)| ≤ es+∑ i, (er i+(|a i|*eb i+|y i|*ea i))''', '''
  exact error_round_compose out _ _ es _ hs (error_dot_products p a b x y er ea eb hr ha hb)
''',imports=SUM,deps=('error-dot-products',))
err('error-reduction-prefix', '''(s t v u es ev er out : ℝ) (hs : |s-t| ≤ es) (hv : |v-u| ≤ ev)
 (hr : |out-(s+v)| ≤ er) : |out-(t+u)| ≤ er+(es+ev)''', '''
  exact error_round_compose out (s+v) (t+u) er _ hr (error_add s v t u es ev hs hv)
''',deps=('error-add','error-round-compose'))
err('error-dot-matvec', '''{m n : ℕ} (out : Fin m → ℝ) (p a x er ea : Fin m → Fin n → ℝ)
 (b y eb : Fin n → ℝ) (es : Fin m → ℝ)
 (hs : ∀ j, |out j-(∑ i, p j i)| ≤ es j) (hr : ∀ j i, |p j i-a j i*b i| ≤ er j i)
 (ha : ∀ j i, |a j i-x j i| ≤ ea j i) (hb : ∀ i, |b i-y i| ≤ eb i) :
 ∀ j, |out j-(∑ i, x j i*y i)| ≤ es j+∑ i, (er j i+(|a j i|*eb i+|y i|*ea j i))''', '''
  intro j
  exact error_dot_reduction (out j) (p j) (a j) b (x j) y (er j) (ea j) eb (es j) (hs j) (hr j) (ha j) hb
''',imports=SUM,deps=('error-dot-reduction',))

# Independent matrix jet identities: exact algebra for derivative propagation
# when both matrix and vector are active, to be composed with rounded bounds.
G = '153-matrix-jets'
def jet(pid, statement, body, **kw):
    math(pid, statement, body, group=G, imports=SUM, **kw)

jet('matvec-jvp-polynomial', '''{m n : ℕ} (A D : Fin m → Fin n → ℝ) (x d : Fin n → ℝ) (t : ℝ) (j : Fin m) :
 (∑ i, (A j i+t*D j i)*(x i+t*d i)) =
 (∑ i, A j i*x i)+t*(∑ i, (D j i*x i+A j i*d i))+t*t*(∑ i, D j i*d i)''', '''
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
''')
jet('matvec-vjp-x', '''{m n : ℕ} (A : Fin m → Fin n → ℝ) (s : Fin m → ℝ) (d : Fin n → ℝ) :
 (∑ j, s j*(∑ i, A j i*d i)) = ∑ i, (∑ j, s j*A j i)*d i''', '''
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
''')
jet('matvec-vjp-a', '''{m n : ℕ} (D : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin m → ℝ) :
 (∑ j, s j*(∑ i, D j i*x i)) = ∑ j, ∑ i, (s j*x i)*D j i''', '''
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  ring
''')
jet('matvec-vjp-both', '''{m n : ℕ} (A D : Fin m → Fin n → ℝ) (x d : Fin n → ℝ) (s : Fin m → ℝ) :
 (∑ j, s j*(∑ i, (D j i*x i+A j i*d i))) =
 (∑ j, ∑ i, (s j*x i)*D j i)+(∑ i, (∑ j, s j*A j i)*d i)''', '''
  simp only [Finset.sum_add_distrib, mul_add]
  rw [matvec_vjp_a, matvec_vjp_x]
''',deps=('matvec-vjp-a','matvec-vjp-x'))
jet('matvec-hvp-x', '''{m n : ℕ} (A D : Fin m → Fin n → ℝ) (s ds : Fin m → ℝ) (t : ℝ) (i : Fin n) :
 (∑ j, (A j i+t*D j i)*(s j+t*ds j)) =
 (∑ j, A j i*s j)+t*(∑ j, (D j i*s j+A j i*ds j))+t*t*(∑ j, D j i*ds j)''', '''
  exact matvec_jvp_polynomial (fun i j => A j i) (fun i j => D j i) s ds t i
''',deps=('matvec-jvp-polynomial',))
jet('matvec-hvp-a', '''(s ds x d t : ℝ) : (s+t*ds)*(x+t*d) = s*x+t*(ds*x+s*d)+t*t*(ds*d)''','ring')
jet('matvec-hvp-x-adjoint', '''{m n : ℕ} (A D : Fin m → Fin n → ℝ) (s ds : Fin m → ℝ) (v : Fin n → ℝ) :
 (∑ i, (∑ j, (D j i*s j+A j i*ds j))*v i) =
 (∑ j, s j*(∑ i, D j i*v i))+(∑ j, ds j*(∑ i, A j i*v i))''', '''
  simp only [Finset.sum_add_distrib, add_mul]
  rw [← matvec_vjp_x D s v, ← matvec_vjp_x A ds v]
  congr 2 <;> (apply Finset.sum_congr rfl; intro i hi; ring)
''',deps=('matvec-vjp-x',))
jet('matvec-zero-seed', '''{m n : ℕ} (A : Fin m → Fin n → ℝ) (i : Fin n) : (∑ j, (0:ℝ)*A j i)=0''','simp')
jet('matvec-seed-add', '''{m n : ℕ} (A : Fin m → Fin n → ℝ) (s t : Fin m → ℝ) (i : Fin n) :
 (∑ j, (s j+t j)*A j i) = (∑ j, s j*A j i)+(∑ j, t j*A j i)''','simp [add_mul, Finset.sum_add_distrib]')
jet('matvec-seed-scale', '''{m n : ℕ} (A : Fin m → Fin n → ℝ) (s : Fin m → ℝ) (c : ℝ) (i : Fin n) :
 (∑ j, (c*s j)*A j i) = c*(∑ j, s j*A j i)''','simp [Finset.mul_sum,mul_assoc]')
jet('matvec-constant-a-jvp', '''{m n : ℕ} (A : Fin m → Fin n → ℝ) (x d : Fin n → ℝ) (t : ℝ) (j : Fin m) :
 (∑ i, A j i*(x i+t*d i)) = (∑ i, A j i*x i)+t*(∑ i, A j i*d i)''', '''
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i hi; ring
''')
jet('matvec-constant-x-jvp', '''{m n : ℕ} (A D : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) (j : Fin m) :
 (∑ i, (A j i+t*D j i)*x i) = (∑ i, A j i*x i)+t*(∑ i, D j i*x i)''','simp [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]')
jet('dot-direction-pair', '''{n : ℕ} (a b da db : Fin n → ℝ) :
 (∑ i, (da i*b i+a i*db i)) = (∑ i, da i*b i)+(∑ i, a i*db i)''','exact Finset.sum_add_distrib')
jet('dot-second-direction-pair', '''{n : ℕ} (da db : Fin n → ℝ) :
 (∑ i, (da i*db i+da i*db i)) = 2*(∑ i, da i*db i)''','rw [Finset.sum_add_distrib]; ring')

# Structured memory / lowering: distinct index and write obligations; these
# specifications will later be related to extracted typed Rust operations.
NAT = ('Mathlib.Data.Nat.Basic', 'Mathlib.Data.Fin.Basic', 'Lean.Elab.Tactic.Omega', 'Mathlib.Algebra.BigOperators.Group.Finset.Basic')
G = '156-index-layout'
def idx(pid, statement, body, **kw):
    math(pid, statement, body, group=G, imports=NAT, **kw)

idx('row-major-bounds','''(m n i j : ℕ) (hi : i<m) (hj : j<n) : i*n+j<m*n''','''
  have h := Nat.mul_le_mul_right n (show i+1≤m by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega
''',alternatives=('omega',))
idx('row-major-column','''(n i j : ℕ) (hj : j<n) : (i*n+j)%n=j''','simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hj]')
idx('row-major-row','''(n i j : ℕ) (hj : j<n) : (i*n+j)/n=i''','''
  have hn : 0<n := by omega
  rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj]
  omega
''',alternatives=('rw [Nat.mul_comm i n, Nat.mul_add_div (by omega : 0<n), Nat.div_eq_of_lt hj]; omega',))
idx('row-major-injective','''(n i j k l : ℕ) (hj : j<n) (hl : l<n) (h : i*n+j=k*n+l) : i=k ∧ j=l''','''
  constructor
  · have h' := congrArg (fun x : ℕ => x/n) h
    simpa [row_major_row n i j hj,row_major_row n k l hl] using h'
  · have h' := congrArg (fun x : ℕ => x%n) h
    simpa [row_major_column n i j hj,row_major_column n k l hl] using h'
''',deps=('row-major-column','row-major-row'))
idx('row-major-inverse','''(n k : ℕ) (hn : 0<n) : (k/n)*n+k%n=k''','simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div k n')
idx('row-major-inverse-bounds','''(m n k : ℕ) (hn : 0<n) (hk : k<m*n) : k/n<m ∧ k%n<n''','exact ⟨(Nat.div_lt_iff_lt_mul hn).2 hk,Nat.mod_lt _ hn⟩')
idx('offset-within-span','''(base count capacity i : ℕ) (hc : base+count≤capacity) (hi : i<count) : base+i<capacity''','omega')
idx('span-disjoint','''(a b na nb i j : ℕ) (hab : a+na≤b) (hi : i<na) (hj : j<nb) : a+i≠b+j''','omega')
idx('span-alignment','''(a i j : ℕ) (h : a+i=a+j) : i=j''','omega')
idx('prefix-slot-bounds','''(n i j : ℕ) (hi : i<n) (hj : j≤i) : j<n''','omega')
idx('allocation-append-bounds','''(old added capacity i : ℕ) (h : old+added≤capacity) (hi : i<added) : old+i<capacity''','omega')
idx('allocation-preserves-prefix','''(old added i j : ℕ) (hi : i<old) (hj : j<added) : i≠old+j''','omega')
idx('chronological-edge-acyclic','''(a b c : ℕ) (h : a<b) (h' : b<c) : a<c''','omega')
idx('reverse-index-remaining','''(n k : ℕ) (hk : k<n) : n-1-k<n''','omega')
idx('reverse-index-involution','''(n k : ℕ) (hk : k<n) : n-1-(n-1-k)=k''','omega')
idx('reverse-edge-unprocessed','''(n i j : ℕ) (hi : i<n) (hj : j<i) : n-1-i<n-1-j''','omega')
idx('integer-add-admission','''(a b limit : ℕ) : a+b≤limit ↔ a≤limit ∧ b≤limit-a''','omega')
idx('integer-sub-admission','''(a b : ℕ) : b≤a ↔ a-b+b=a''','omega')
idx('integer-mul-admission','''(a b limit : ℕ) (hb : 0<b) : a*b≤limit ↔ a≤limit/b''','exact (Nat.le_div_iff_mul_le hb).symm')
idx('category-lookup-fin','''(n i : ℕ) (h : i<n) : (⟨i,h⟩ : Fin n).val=i''','rfl')

# Gather/scatter and broadcast contraction identities, including repeated
# targets. The scatter sum is independent of traversal/mutation order.
G = '154-gather-scatter'
def scat(pid, statement, body, **kw):
    math(pid, statement, body, group=G, imports=SUM, **kw)

scat('gather-jvp','''{m n : ℕ} (g : Fin m → Fin n) (x d : Fin n → ℝ) (t : ℝ) (j : Fin m) :
 (fun i => x i+t*d i) (g j)=x (g j)+t*d (g j)''','rfl')
scat('scatter-adjoint','''{m n : ℕ} (g : Fin m → Fin n) (s : Fin m → ℝ) (d : Fin n → ℝ) :
 (∑ j, s j*d (g j)) = ∑ i, (∑ j, if g j=i then s j else 0)*d i''','''
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j hj
  simp only [ite_mul,zero_mul]
  simp [eq_comm]
''',alternatives=('classical\nsimp only [Finset.sum_mul]\nrw [Finset.sum_comm]\napply Finset.sum_congr rfl; intro j hj\nsimp [ite_mul,eq_comm]',))
scat('scatter-seed-add','''{m n : ℕ} (g : Fin m → Fin n) (s t : Fin m → ℝ) (i : Fin n) :
 (∑ j, if g j=i then s j+t j else 0) = (∑ j, if g j=i then s j else 0)+(∑ j, if g j=i then t j else 0)''','''
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  split <;> simp_all
''')
scat('scatter-seed-scale','''{m n : ℕ} (g : Fin m → Fin n) (s : Fin m → ℝ) (c : ℝ) (i : Fin n) :
 (∑ j, if g j=i then c*s j else 0) = c*(∑ j, if g j=i then s j else 0)''','''
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  split <;> simp_all
''')
scat('scatter-zero-seed','''{m n : ℕ} (g : Fin m → Fin n) (i : Fin n) : (∑ j, if g j=i then (0:ℝ) else 0)=0''','simp')
scat('scatter-repeated-target','''{m : ℕ} (s : Fin m → ℝ) (n : ℕ) (i : Fin n) :
 (∑ j, if (fun _ : Fin m => i) j=i then s j else 0) = ∑ j, s j''','simp')
scat('scatter-absent-target','''{m n : ℕ} (g : Fin m → Fin n) (s : Fin m → ℝ) (i : Fin n) (h : ∀ j, g j≠i) :
 (∑ j, if g j=i then s j else 0)=0''','simp [h]')
scat('scatter-error-coordinate','''{m n : ℕ} (g : Fin m → Fin n) (s t e : Fin m → ℝ) (i : Fin n) (h : ∀ j, |s j-t j|≤e j) :
 |(∑ j, if g j=i then s j else 0)-(∑ j, if g j=i then t j else 0)| ≤ ∑ j, if g j=i then e j else 0''','''
  apply error_finite_sum
  intro j; split <;> simp_all
''',deps=('error-finite-sum',))
scat('broadcast-adjoint','''{m : ℕ} (s : Fin m → ℝ) (d : ℝ) : (∑ i, s i*d) = (∑ i, s i)*d''','exact (Finset.sum_mul ..).symm')
scat('broadcast-hvp','''{m : ℕ} (s ds : Fin m → ℝ) (t : ℝ) :
 (∑ i, s i+t*ds i)=(∑ i, s i)+t*(∑ i, ds i)''','simp [Finset.sum_add_distrib,Finset.mul_sum]')

# Local triangular solve residual and implicit jet equations. The actual
# triangular traversal, division guards and global error recurrence are later
# native obligations; these row identities must precede that refinement.
G = '154-triangular-solve'
def tri(pid, statement, body, **kw):
    math(pid, statement, body, group=G, imports=SUM, **kw)

tri('triangular-row-unique','''(a b s x y : ℝ) (ha : a≠0) (hx : a*x+s=b) (hy : a*y+s=b) : x=y''','''
  have h : a*(x-y)=0 := by linarith only [hx,hy,show a*(x-y)=a*x-a*y by ring]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
''')
tri('triangular-row-solve','''(a b s : ℝ) (ha : a≠0) : a*((b-s)/a)+s=b''','field_simp <;> ring')
tri('triangular-row-jvp','''(a da b db s ds x : ℝ) (ha : a≠0) : da*x+a*((db-ds-da*x)/a)+ds=db''','field_simp <;> ring')
tri('triangular-row-second','''(a da dda ddb dds x dx : ℝ) (ha : a≠0) : dda*x+2*da*dx+a*((ddb-dds-dda*x-2*da*dx)/a)+dds=ddb''','field_simp <;> ring')
tri('triangular-residual-error','''(a b s x estimate : ℝ) (ha : a≠0) (h : a*x+s=b) :
 |estimate-x|=|(a*estimate+s-b)/a|''','''
  congr 1
  apply (eq_div_iff ha).2
  linarith only [h, show (estimate-x)*a=a*estimate-a*x by ring]
''')
tri('triangular-residual-bound','''(a b s x estimate e lower : ℝ) (ha : a≠0) (hl : 0<lower) (hl' : lower≤|a|)
 (h : a*x+s=b) (hr : |a*estimate+s-b|≤e) : |estimate-x|≤e/lower''','''
  rw [triangular_residual_error a b s x estimate ha h,abs_div]
  exact (div_le_div_of_nonneg_right hr (abs_nonneg a)).trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans hr) hl hl')
''',deps=('triangular-residual-error',),alternatives=('rw [triangular_residual_error a b s x estimate ha h, abs_div]\nexact (div_le_div_of_nonneg_right hr (abs_nonneg a)).trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans hr) hl hl\')',))
tri('triangular-row-product-jvp','''{n : ℕ} (a da x dx : Fin n → ℝ) (t : ℝ) :
 (∑ i, (a i+t*da i)*(x i+t*dx i)) = (∑ i, a i*x i)+t*(∑ i, (da i*x i+a i*dx i))+t*t*(∑ i, da i*dx i)''','''
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi; ring
''')

# Stable fixed-data likelihood/reduction error foundations (no verified exp,
# log, gamma or other special-function machine provider is assumed).
G = 'provider-error-composition'
def prov(pid, statement, body, **kw):
    math(pid, statement, body, group=G, **kw)

prov('positive-interval-reciprocal-error','''(a b lower : ℝ) (hl : 0<lower) (ha : lower≤a) (hb : lower≤b) :
 |a⁻¹-b⁻¹| ≤ |a-b|/(lower*lower)''','''
  have ha0 : 0<a := hl.trans_le ha
  have hb0 : 0<b := hl.trans_le hb
  rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp; ring, abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hl hl) (mul_le_mul ha hb hl.le ha0.le)
''')
prov('positive-interval-division-error','''(a b x y el : ℝ) (hl : 0<el) (hb : el≤b) (hy : el≤y) :
 |a/b-x/y| ≤ |a|*(|b-y|/(el*el))+|y⁻¹|*|a-x|''','''
  simp only [div_eq_mul_inv]
  exact error_mul a b⁻¹ x y⁻¹ |a-x| _ le_rfl (positive_interval_reciprocal_error b y el hl hb hy)
''',deps=('positive-interval-reciprocal-error','error-mul'))
prov('interval-difference-radius','''(estimate truth lower upper : ℝ) (hl : lower≤truth) (hu : truth≤upper) :
 |estimate-truth| ≤ max (estimate-lower) (upper-estimate)''','''
  rw [abs_le]
  constructor
  · linarith [le_max_right (estimate-lower) (upper-estimate)]
  · linarith [le_max_left (estimate-lower) (upper-estimate)]
''')
prov('range-magnitude-bound','''(x a b : ℝ) (h1 : a≤x) (h2 : x≤b) : |x|≤max |a| |b|''','''
  rw [abs_le]; constructor
  · linarith [neg_abs_le a,le_max_left |a| |b|]
  · linarith [le_abs_self b,le_max_right |a| |b|]
''')
prov('weighted-reduction-error','''{n : ℕ} (a b w e : Fin n → ℝ) (h : ∀ i, |a i-b i|≤e i) :
 |(∑ i, w i*a i)-(∑ i, w i*b i)|≤∑ i, |w i|*e i''','''
  apply error_finite_sum
  intro i
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
''',imports=SUM,deps=('error-finite-sum',))
prov('normal-quadratic-error','''(x y e : ℝ) (h : |x-y|≤e) : |(-x*x/2)-(-y*y/2)|≤(|x|+|y|)*e/2''','''
  have hs := error_square x y e h
  rw [show -x*x/2 - -y*y/2 = -(x*x-y*y)/2 by ring,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith
''',deps=('error-square',))
prov('bernoulli-logit-score-error','''(p q y ep : ℝ) (h : |p-q|≤ep) : |(y-p)-(y-q)|≤ep''','''
  rw [show (y-p)-(y-q) = -(p-q) by ring,abs_neg]; exact h
''')
prov('bernoulli-logit-curvature-error','''(p q e : ℝ) (hp : 0≤p) (hp' : p≤1) (hq : 0≤q) (hq' : q≤1) (he : |p-q|≤e) :
 |p*(1-p)-q*(1-q)|≤e''','''
  rw [show p*(1-p)-q*(1-q) = (p-q)*(1-p-q) by ring,abs_mul]
  have h : |1-p-q|≤1 := by rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ |p-q|*1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ e := by simpa using he
''')
prov('poisson-log-score-error','''(rate approx count er : ℝ) (h : |rate-approx|≤er) : |(count-rate)-(count-approx)|≤er''','''
  rw [show (count-rate)-(count-approx) = -(rate-approx) by ring,abs_neg]; exact h
''')
prov('poisson-log-curvature-error','''(rate approx er : ℝ) (h : |rate-approx|≤er) : |-rate - -approx|≤er''','''
  rw [show -rate - -approx = -(rate-approx) by ring,abs_neg]; exact h
''')

# This list is generated from the existing registry so every whole-group
# gap is visible even if no candidate for it exists in the current wave.
registry = json.loads((ROOT/'research/verification/maturity.json').read_text())
helpers = json.loads((ROOT/'research/verification/native-registry.json').read_text())
roadmap = {
    'schema_version': 1,
    'scope': 'Registry snapshot and open obligation queue; not a certification claim.',
    'groups': [{'operation': r['operation'], 'reference_level': r['verified_reference_level'],
                'whole_group_l4': r.get('native_l4', {}).get('complete', False),
                'scoped_paths': sorted(r.get('native_l4', {}).get('verified_scoped_paths', {})),
                'remaining': r['remaining']} for r in registry['operations']],
    'native_helper_caller_obligations': [r for r in helpers['algorithms'] if r['caller_status'] != 'proved'],
    'conditional_native_obligations': helpers['conditional'],
    'next_waves': [
        {'scope': '151 full native admission', 'remaining': 'Compose complete local policies with input initialization, chronological forward and reverse traversal, and public output/rejection; verify accepted and rejected paths.'},
        {'scope': '152–155 rounded structured AD', 'remaining': 'Implement/extract and prove rounded native dot, matrix, gather/scatter, triangular solve and graph compositions; connect to classical derivatives and per-component error budgets.'},
        {'scope': '156 typed lowering and memory', 'remaining': 'Prove typed lowering, prepared plan, allocation, lifetimes, discrete policies and default executor call sites; close registered helper caller obligations.'},
        {'scope': 'certified numerical providers', 'remaining': 'Specify exact domain/exception behavior, implement or integrate verified exp/log/sigmoid/softplus and special-function providers; prove certified convergence, rounding and derivative error bounds.'},
        {'scope': 'densities and optimized paths', 'remaining': 'Refine fused likelihoods, fixed-data rewrites, mixed precision and SIMD with native schedule, domain, range, arithmetic and caller contracts; distinguish backend-specific claims.'},
    ],
}
(BASE.parent/'l4-roadmap.json').write_text(json.dumps(roadmap, indent=2, ensure_ascii=False)+'\n')
MANIFEST.write_text(json.dumps({'schema_version':1,'batch_id':'l4-wave1','description':'Exploratory native admission and rounded structured AD specification obligations. Passed candidates are not L4 certification.', 'problems':P},indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
print(f'{len(P)} proof problems, {sum(len(p["candidates"]) for p in P)} candidates')
