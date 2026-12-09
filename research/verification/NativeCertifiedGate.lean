import NativeCertifiedRequest

/-! Mandatory result gate. The candidate producer may fail or propose arbitrary
words. Only the exact-rational checker can produce a receipt. The receipt is
bound to the entire canonical request, including the observed native words. -/
namespace AxiomADResearch.NativeCertifiedGate
open Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding
  NativeScalarGraphReal NativeScalarGraphCompiler NativeOutputBudget NativeCertifiedRequest

structure TraceCandidate where
  expected : Words
  rows : Rows
  indices : Indices
  words : Words
  actual : Words

abbrev Producer := {k : Nat} → Prepared k → Option TraceCandidate

structure Receipt where
  echo : List Nat
  radii : List ℚ

def admit (p : Prepared k) (c : TraceCandidate) (observed : List U64) (tol : ℚ) : Option (List ℚ) :=
  match certifyShapedBatch p.model p.tape p.output p.inputs p.directions c.expected c.rows c.indices c.words c.actual
      p.coordinates observed tol |>.match with
  | .ok (some rs) => some rs
  | _ => none

theorem admit_sound (p : Prepared k) (c : TraceCandidate) (observed : List U64) (tol : ℚ) (rs : List ℚ)
    (h : admit p c observed tol = some rs) :
    BatchPost p.model (prefixEnv p.inputs k) (prefixEnv p.directions k) tol p.coordinates observed rs := by
  have hs := certifyShapedBatch_spec p.model p.tape p.output p.inputs p.directions c.expected c.rows c.indices c.words c.actual p.coordinates observed tol
  unfold admit at h
  split at h
  next es he =>
    have he' := Result.match.isOk.mp he
    rw [he'] at hs
    have eq : es = rs := Option.some.inj h
    subst es
    exact (WP.spec_ok _).mp hs rs rfl
  next _ => contradiction

theorem batch_lengths (r : NativeShapedTape.Request k) (x d : Env k) (tol : ℚ)
    (cs : List (Coordinate k)) (ws : List U64) (rs : List ℚ)
    (h : BatchPost r x d tol cs ws rs) : cs.length = ws.length ∧ ws.length = rs.length := by
  induction cs generalizing ws rs with
  | nil => cases ws <;> cases rs <;> simp [BatchPost] at h ⊢
  | cons c cs ih =>
    cases ws <;> cases rs <;> simp only [BatchPost] at h
    case cons.cons w ws e es =>
      obtain ⟨hl,hr⟩ := ih ws es h.2.2.2
      simp [hl,hr]

def certifyPacket (xs : List Nat) (producer : Producer) : Option Receipt := do
  let packet ← decode xs
  let p ← prepare packet.request
  let c ← producer p
  let radii ← admit p c packet.observed packet.request.tolerance
  some ⟨encode packet,radii⟩

/-- The returned receipt identifies the *same* request, the *same* observed
words, and a sound bound for every requested public coordinate in order. -/
def ReceiptSound (xs : List Nat) (receipt : Receipt) : Prop :=
  receipt.echo = xs ∧ ∃ (packet : Packet) (p : Prepared packet.request.flat.length),
    decode xs = some packet ∧ prepare packet.request = some p ∧ Bound packet.request p ∧
    packet.request.projection.length = packet.observed.length ∧ packet.observed.length = receipt.radii.length ∧
    BatchPost p.model (prefixEnv p.inputs packet.request.flat.length)
      (prefixEnv p.directions packet.request.flat.length) packet.request.tolerance
      p.coordinates packet.observed receipt.radii

theorem certifyPacket_sound (xs : List Nat) (producer : Producer) (receipt : Receipt)
    (h : certifyPacket xs producer = some receipt) : ReceiptSound xs receipt := by
  unfold certifyPacket at h
  cases hp : decode xs with
  | none => simp [hp] at h
  | some packet =>
    rw [hp] at h
    change (do let p ← prepare packet.request; let c ← producer p; let rs ← admit p c packet.observed packet.request.tolerance; some ⟨encode packet,rs⟩) = some receipt at h
    cases hq : prepare packet.request with
    | none => simp [hq] at h
    | some p =>
      rw [hq] at h
      change (do let c ← producer p; let rs ← admit p c packet.observed packet.request.tolerance; some ⟨encode packet,rs⟩) = some receipt at h
      cases hc : producer p with
      | none => simp [hc] at h
      | some c =>
        rw [hc] at h
        change (do let rs ← admit p c packet.observed packet.request.tolerance; some ⟨encode packet,rs⟩) = some receipt at h
        cases hr : admit p c packet.observed packet.request.tolerance with
        | none => simp [hr] at h
        | some rs =>
          rw [hr] at h
          change some (⟨encode packet,rs⟩ : Receipt) = some receipt at h
          cases h
          have hb := prepare_bound _ _ hq
          have hs := admit_sound p c packet.observed packet.request.tolerance rs hr
          obtain ⟨hl,he⟩ := batch_lengths _ _ _ _ _ _ _ hs
          exact ⟨decode_exact _ _ hp,packet,p,hp,hq,hb,(bound_coordinates _ _ hb).symm.trans hl,he,hs⟩

/-- Fail closed: no receipt means no release. Output words are read from the
original admitted packet, never from the untrusted candidate or response. -/
def release (xs : List Nat) (receipt : Option Receipt) : Option (List U64 × List ℚ) := do
  let r ← receipt
  if r.echo != xs then none else
    let packet ← decode xs
    if packet.observed.length != r.radii.length then none else some (packet.observed,r.radii)

theorem release_without_receipt (xs : List Nat) : release xs none = none := rfl

theorem release_wrong_echo (xs : List Nat) (r : Receipt) (h : r.echo ≠ xs) : release xs (some r) = none := by
  change (if r.echo != xs then none else _) = none
  simp [h]

theorem release_certified (xs : List Nat) (producer : Producer) (ws : List U64) (rs : List ℚ)
    (h : release xs (certifyPacket xs producer) = some (ws,rs)) :
    ∃ (packet : Packet) (p : Prepared packet.request.flat.length), decode xs = some packet ∧ Bound packet.request p ∧
      ws = packet.observed ∧ BatchPost p.model (prefixEnv p.inputs packet.request.flat.length)
        (prefixEnv p.directions packet.request.flat.length) packet.request.tolerance p.coordinates ws rs := by
  cases hr : certifyPacket xs producer with
  | none => rw [hr,release_without_receipt] at h; contradiction
  | some r =>
    obtain ⟨he,packet,p,hp,_,hb,_,hl,hs⟩ := certifyPacket_sound _ _ _ hr
    rw [hr] at h
    change (if r.echo != xs then none else _) = some (ws,rs) at h
    simp only [he,bne_self_eq_false] at h
    rw [hp] at h
    change (if packet.observed.length != r.radii.length then none else some (packet.observed,r.radii)) = some (ws,rs) at h
    simp [hl] at h
    obtain ⟨hws,hrs⟩ := h
    subst ws; subst rs
    exact ⟨packet,p,hp,hb,rfl,hs⟩

end AxiomADResearch.NativeCertifiedGate
