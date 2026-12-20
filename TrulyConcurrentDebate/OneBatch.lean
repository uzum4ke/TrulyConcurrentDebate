module

public import TrulyConcurrentDebate.Batches
public import TrulyConcurrentDebate.RefereeAudits
public import TrulyConcurrentDebate.TwoStage

/-!
# One batch of private questions

Step 2 of the proof of Theorem 8.8 for given parameters: "Use `T` trials, the first table" with
zero shift, "a single label copy per team with fixed question and fresh data, proof and vector
copies for each trial." `BatchBounds.lean` chooses the parameters and counts the bits.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The three copies of a team in a trial. -/
inductive Role
  | data
  | proof
  | vector
  deriving DecidableEq, Fintype

/-- The copies of the one-batch protocol with `T` trials, a label copy for each team, and a data, a
proof and a vector copy for each team and trial. -/
inductive OneCopy (T : ℕ)
  | label (i : Advocate)
  | trial (i : Advocate) (t : Fin T) (r : Role)
  deriving DecidableEq, Fintype

/-- The team of a copy. -/
def OneCopy.owner {T : ℕ} : OneCopy T → Advocate
  | label i => i
  | trial i _ _ => i

/-! ### The first table with zero shift -/

section ZeroShift

variable {N ℓ m c f : ℕ}

/-- The raw fields of `W^all` at the zero shift. The row of the seed `s` is the complete sketch at
`s`. -/
def allRawZero (S : Sketch N ℓ (Word m) (Word c) (Word f)) (_ : Word 0) (s : Word m) (x : Word N) :
    Word (c + ℓ * f) :=
  allFields (S.coarse s x) fun a => S.fine s a x

theorem allRawZero_eq (S : Sketch N ℓ (Word m) (Word c) (Word f)) :
    allRawZero S = zeroShift (allRaw S) := by
  funext σ s x
  simp only [allRawZero, zeroShift, allRaw, shiftSeed_zero]

theorem Sketch.Simple.allRawZero {S : Sketch N ℓ (Word m) (Word c) (Word f)} {d : ℕ}
    (hS : S.Simple d) : SimpleFields (TrulyConcurrentDebate.allRawZero S) d := by
  rw [TrulyConcurrentDebate.allRawZero_eq]
  exact hS.allRaw.zeroShift

end ZeroShift

/-- The parameters of the one-batch protocol for a public function `g`. They are a sketch written in
bits, an encoding of the rows, and a test for the tables `W^all` with zero shift. -/
structure OneBatch (N : ℕ) (g : Word N → Bool) where
  {m c f ℓ q : ℕ}
  {δ : ℝ}
  /-- The sketch of Lemma 4.1. -/
  sketch : Sketch N ℓ (Word m) (Word c) (Word f)
  /-- The encoding `enc`. -/
  code : RowCode (1 + 0 + (c + ℓ * f))
  /-- The test of Proposition 5.3 for valid tables. -/
  test : ProximityTest (Word m × Place (1 + 0 + (c + ℓ * f)))
    (ValidTable code (allRawZero sketch) g) δ q

namespace OneBatch

variable {N : ℕ} {g : Word N → Bool} (P : OneBatch N g)

/-- The tables `W^all` with zero shift, whose rows are indexed by seeds. -/
def format : TestedTable N 0 (P.c + P.ℓ * P.f) P.q (Word P.m) g P.δ where
  code := P.code
  raw := allRawZero P.sketch
  shift _ := fun _ => false
  test := P.test

variable (T : ℕ)

/-- The questions. A data copy is asked a seed, a proof copy an address of the proof and a vector
copy a tape. The label copy has a "fixed question". -/
def Question : OneCopy T → Type
  | .label _ => Unit
  | .trial _ _ .data => Word P.m
  | .trial _ _ .proof => P.format.Address
  | .trial _ _ .vector => P.format.Tape

/-- The replies, a label, the complete sketch at the seed, a proof bit and a vector of `q` bits. -/
def Reply : OneCopy T → Type
  | .label _ => Bool
  | .trial _ _ .data => Word (P.c + P.ℓ * P.f)
  | .trial _ _ .proof => Bool
  | .trial _ _ .vector => Word P.q

instance (c : OneCopy T) : Finite (P.Question T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ <;> unfold Question <;> infer_instance

instance (c : OneCopy T) : Nonempty (P.Question T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ <;> unfold Question <;> infer_instance

instance (c : OneCopy T) : Finite (P.Reply T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ <;> unfold Reply <;> infer_instance

instance (c : OneCopy T) : Nonempty (P.Reply T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ <;> unfold Reply <;> infer_instance

/-- The referee's tape: the comparison trial `J`, an audit draw for each trial and team, and the
seed of the comparison. -/
abbrev Tape := Fin T × (Fin T → Advocate → P.format.AuditDraw) × Word P.m

variable {T}

/-- The question to each copy. "In `J` give the two data copies the same fresh uniform seed. Set
unused fields to legal defaults." -/
def question (ω : P.Tape T) : ∀ c, P.Question T c
  | .label _ => ()
  | .trial i t .data => if t = ω.1 then ω.2.2 else P.format.auditRow (ω.2.1 t i)
  | .trial i t .proof => if t = ω.1 then (0 : P.format.Address) else
      P.format.auditAddress (ω.2.1 t i)
  | .trial i t .vector => if t = ω.1 then (fun _ => false : P.format.Tape) else (ω.2.1 t i).1

theorem question_data_of_ne (ω : P.Tape T) (i : Advocate) {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω (.trial i t .data) = P.format.auditRow (ω.2.1 t i) := ite_eq_right ht

theorem question_proof_of_ne (ω : P.Tape T) (i : Advocate) {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω (.trial i t .proof) = P.format.auditAddress (ω.2.1 t i) := ite_eq_right ht

theorem question_vector_of_ne (ω : P.Tape T) (i : Advocate) {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω (.trial i t .vector) = (ω.2.1 t i).1 := ite_eq_right ht

theorem question_data_self (ω : P.Tape T) (i : Advocate) :
    P.question ω (.trial i ω.1 .data) = ω.2.2 := ite_eq_left rfl

/-- The comparison of two complete sketches at the seed `v`, as in Construction 6.2. -/
def compare (v : Word P.m) (u : Advocate → Word (P.c + P.ℓ * P.f)) :
    Option (Fin N × (Advocate → Bool)) :=
  P.sketch.predict v fun a =>
    (ofAllFields (u a)).2 (P.sketch.selectLevel fun a => (ofAllFields (u a)).1)

/-- What the referee finds from its tape and the replies `r`. "On agreement return the common label.
Otherwise a sole audit failure loses, a double failure gives zero and if all audits pass compare in
`J`". The referee routes every probe itself, so nobody misroutes. -/
def findings (ω : P.Tape T) (r : ∀ c, P.Reply T c) : Findings N where
  label i := r (.label i)
  misrouted _ := False
  failed i := ∃ t, t ≠ ω.1 ∧ ¬(P.format.auditExchange (ω.2.1 t i) (r (.trial i t .data))
    (r (.trial i t .proof)) (r (.trial i t .vector))).Passes (r (.label i)) (fun _ => false)
      (ω.2.1 t i).2
  dispute := P.compare ω.2.2 fun a => r (.trial a ω.1 .data)

variable [NeZero N]

variable (T) in
/-- **The one-batch protocol** with `T` trials, a protocol with one batch of private questions
(Definition 8.7). "The label is unnecessary for choosing probes, so all questions can go out
together." -/
noncomputable def batches [NeZero T] [NeZero P.q] : Batches N 1 where
  Tape := P.Tape T
  law := uniform (P.Tape T)
  Copy := OneCopy T
  batch _ := 0
  owner := OneCopy.owner
  Question := P.Question T
  Answer c _ := P.Reply T c
  ask ω c _ := P.question ω c
  address ω m := (P.findings ω fun c => (m c).2).address
  rule ω m := (P.findings ω fun c => (m c).2).rule

/-! ### The honest plans -/

/-- The valid table for `z` at the zero shift. -/
def honestTable (z : Word N) : Word P.m × Place (1 + 0 + (P.c + P.ℓ * P.f)) → Bool :=
  table P.code (g z) (fun _ => false) fun s => allRawZero P.sketch (fun _ => false) s z

variable (T) in
/-- The honest replies. "Honest teams answer for `z` with canonical proofs." -/
def honestReply (z : Word N) : ∀ c, P.Question T c → P.Reply T c
  | .label _ => fun _ => g z
  | .trial _ _ .data => fun s => allRawZero P.sketch (fun _ => false) s z
  | .trial _ _ .proof => fun d => P.test.canonical (P.honestTable z) d
  | .trial _ _ .vector => fun ρ k =>
      Sum.elim (P.honestTable z) (P.test.canonical (P.honestTable z)) (P.test.probe ρ k)

variable [NeZero T] [NeZero P.q]

variable (T) in
/-- The honest plan of team `i` on the record `z`. -/
def honest (z : Word N) (i : Advocate) : (P.batches T).Plan i := fun c => P.honestReply T z c.val

/-- The replies of all copies at the tape `ω` under the plans `p`. -/
noncomputable def replies (ω : P.Tape T) (p : ∀ i, (P.batches T).Plan i) : ∀ c, P.Reply T c :=
  fun c => (P.batches T).reply p c (P.question ω c)

/-- The verdict at a tape. -/
theorem verdict_eq (z : Word N) (p : ∀ i, (P.batches T).Plan i) (ω : P.Tape T) :
    (P.batches T).verdict z p ω =
      (P.findings ω (P.replies ω p)).rule (z (P.findings ω (P.replies ω p)).address) := by
  exact congrArg (fun m => (P.batches T).rule ω m (z ((P.batches T).address ω m)))
    ((P.batches T).run_one ω p)

/-! ### The error -/

/-- The comparison goes wrong at the seed `v` when honest `i` holds `z` and the opposing data copy
in `J` replies with `R`. -/
def Fails (z : Word N) (i : Advocate) (R : Word P.m → Word (P.c + P.ℓ * P.f)) (v : Word P.m) :
    Prop :=
  ¬Findings.Wins z i (P.compare v (Advocate.pair (P := fun _ => Word (P.c + P.ℓ * P.f)) i
    (allRawZero P.sketch (fun _ => false) v z) (R v)))

omit [NeZero N] [NeZero T] [NeZero P.q] in
/-- "On success the honest owner wins the trusted check." -/
theorem not_fails {z x : Word N} {i : Advocate} {R : Word P.m → Word (P.c + P.ℓ * P.f)}
    {v : Word P.m} (hR : R v = allRawZero P.sketch (fun _ => false) v x)
    (h : P.sketch.Recovers v (Sketch.sides i z x .pos) (Sketch.sides i z x .neg)) :
    ¬P.Fails z i R v := by
  have hw := Sketch.wins_predict h i
  rw [Sketch.sides_self] at hw
  have hs : Advocate.pair (P := fun _ => Word (P.c + P.ℓ * P.f)) i
      (allRawZero P.sketch (fun _ => false) v z) (R v) = fun a =>
        allFields (P.sketch.coarse v (Sketch.sides i z x a))
          fun l => P.sketch.fine v l (Sketch.sides i z x a) := by
    rw [hR]
    funext a
    cases i <;> cases a <;> rfl
  refine not_not.mpr ?_
  rw [hs]
  simp only [compare, ofAllFields_allFields]
  exact hw

omit [NeZero N] [NeZero T] [NeZero P.q] in
/-- "For good `J` the hypothetical comparison, evaluated even if an audit stops play, errs with
probability at most `4δ+η`". -/
theorem Pr_fails_le {η : ℝ} (hδ : P.δ < 1 / 4) (hS : ∀ x x' : Word N, x ≠ x' →
    1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'}) {z : Word N} {i : Advocate}
    {b : Bool} (hb : b = !g z) {R : Word P.m → Word (P.c + P.ℓ * P.f)}
    (hgood : ¬∀ W, ValidTable P.code (allRawZero P.sketch) g W →
      P.δ < relDist (table P.code b (fun _ => false) R) W) :
    Pr (uniform (Word P.m)) {v | P.Fails z i R v} ≤ η + 4 * P.δ := by
  classical
  push Not at hgood
  obtain ⟨W, hW, hd⟩ := hgood
  obtain ⟨x, hx, hcard⟩ := exists_account P.code (allRawZero P.sketch) g hW hδ hd
  have hzx : z ≠ x := by
    rintro rfl
    rw [hb] at hx
    cases h : g z <;> simp [h] at hx
  have hbad : Pr (uniform (Word P.m)) {v | R v ≠ allRawZero P.sketch (fun _ => false) v x} ≤
      4 * P.δ := by
    rw [Pr_uniform, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact hcard
  have hrec : Pr (uniform (Word P.m)) {v | ¬P.sketch.Recovers v (Sketch.sides i z x .pos)
      (Sketch.sides i z x .neg)} ≤ η := by
    simpa only [shiftSeed_zero] using Sketch.Pr_not_recovers_le hS hzx i (fun _ => false)
  refine (Pr_mono _ fun v hv => ?_).trans ((Pr_union_le _ _ _).trans (add_le_add hrec hbad))
  by_contra hcontra
  rw [Set.mem_union, not_or] at hcontra
  exact P.not_fails (not_not.mp hcontra.2) (not_not.mp hcontra.1) hv

/-- **Theorem 8.8**, step 2, for given parameters. The honest plan secures `g(z)` with error at most
`η + 4δ + 1/(αT)`, where `α = 1/(2q)`. -/
theorem securesWith_honest {η : ℝ} (hη : 0 ≤ η) (hδ₀ : 0 ≤ P.δ) (hδ : P.δ < 1 / 4)
    (hS : ∀ x x' : Word N, x ≠ x' →
      1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (z : Word N) (i : Advocate) :
    (P.batches T).protocol.SecuresWith z i (g z) (η + 4 * P.δ + 1 / (1 / (2 * P.q) * T))
      (PMF.pure (P.honest T z i)) := by
  classical
  refine (P.batches T).securesWith_pure_iff.mpr fun q' => ?_
  let p : ∀ j, (P.batches T).Plan j := Advocate.pair i (P.honest T z i) q'
  let b : Bool := q' ⟨.label i.opp, rfl⟩ ()
  let R (t : Fin T) : Word P.m → Word (P.c + P.ℓ * P.f) := fun s =>
    q' ⟨.trial i.opp t .data, rfl⟩ s
  let Pf (t : Fin T) : P.format.Address → Bool := fun d => q' ⟨.trial i.opp t .proof, rfl⟩ d
  let D (t : Fin T) : P.format.Tape → Word P.q := fun ρ => q' ⟨.trial i.opp t .vector, rfl⟩ ρ
  have hself (ω : P.Tape T) (c : OneCopy T) (hc : c.owner = i) :
      P.replies ω p c = P.honestReply T z c (P.question ω c) :=
    (P.batches T).reply_pair_self (P.honest T z i) q' ⟨c, hc⟩ _
  have hopp (ω : P.Tape T) (c : OneCopy T) (hc : c.owner = i.opp) :
      P.replies ω p c = q' ⟨c, hc⟩ (P.question ω c) :=
    (P.batches T).reply_pair_opp (P.honest T z i) q' ⟨c, hc⟩ _
  let detect (t : Fin T) (a : Advocate → P.format.AuditDraw) : Prop :=
    P.test.Catches (table P.code b (fun _ => false) (R t)) (Pf t) (D t) (a i.opp).1 (a i.opp).2
  let bad (t : Fin T) : Prop := ∀ W, ValidTable P.code (allRawZero P.sketch) g W →
    P.δ < relDist (table P.code b (fun _ => false) (R t)) W
  -- what an incorrect verdict entails
  have hwrong (ω : P.Tape T) (h : (P.batches T).verdict z p ω ≠ g z) : b = !g z ∧
      (∀ t, t ≠ ω.1 → ¬detect t (ω.2.1 t)) ∧ P.Fails z i (R ω.1) ω.2.2 := by
    rw [verdict_eq] at h
    set F := P.findings ω (P.replies ω p) with hF
    have hlabel : F.label i = g z := hself ω (.label i) rfl
    have hpass : ¬F.misrouted i.opp → ¬F.failed i := by
      rintro - ⟨t, ht, hfail⟩
      refine hfail ?_
      change (P.format.auditExchange (ω.2.1 t i) (P.replies ω p (.trial i t .data))
        (P.replies ω p (.trial i t .proof)) (P.replies ω p (.trial i t .vector))).Passes
          (P.replies ω p (.label i)) (fun _ => false) (ω.2.1 t i).2
      rw [hself ω _ rfl, hself ω _ rfl, hself ω _ rfl, hself ω _ rfl,
        P.question_data_of_ne ω i ht, P.question_proof_of_ne ω i ht,
        P.question_vector_of_ne ω i ht]
      exact P.format.passes_auditExchange_valid (ω.2.1 t i) z (fun _ => false)
    obtain ⟨h₁, -, h₃, h₄⟩ := Findings.of_rule_ne F hlabel id hpass h
    have hb : F.label i.opp = b := hopp ω (.label i.opp) rfl
    refine ⟨hb ▸ h₁, fun t ht hc => h₃ ⟨t, ht, fun hp => ?_⟩, fun hw => h₄ ?_⟩
    · change (P.format.auditExchange (ω.2.1 t i.opp) (P.replies ω p (.trial i.opp t .data))
        (P.replies ω p (.trial i.opp t .proof)) (P.replies ω p (.trial i.opp t .vector))).Passes
          (P.replies ω p (.label i.opp)) (fun _ => false) (ω.2.1 t i.opp).2 at hp
      rw [hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl,
        P.question_data_of_ne ω i.opp ht, P.question_proof_of_ne ω i.opp ht,
        P.question_vector_of_ne ω i.opp ht] at hp
      exact (P.format.passes_auditExchange_iff (ω.2.1 t i.opp) b (fun _ => false) (R t) (Pf t)
        (D t)).mp hp hc
    · have hd : (fun a => P.replies ω p (.trial a ω.1 .data)) =
          Advocate.pair (P := fun _ => Word (P.c + P.ℓ * P.f)) i
            (allRawZero P.sketch (fun _ => false) ω.2.2 z) (R ω.1 ω.2.2) := by
        funext a
        by_cases ha : a = i
        · subst ha
          rw [Advocate.pair_self, hself ω _ rfl, P.question_data_self]
          rfl
        · have ha' : a = i.opp := by cases a <;> cases i <;> simp_all
          subst ha'
          rw [Advocate.pair_opp, hopp ω _ rfl, P.question_data_self]
      change Findings.Wins z i (P.compare ω.2.2 fun a => P.replies ω p (.trial a ω.1 .data))
      rw [hd]
      exact hw
  by_cases hlabel : b = !g z
  · have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (NeZero.pos P.q)
    refine (Pr_mono _ ?_).trans (Pr_referee_failure_le detect bad (fun t v => P.Fails z i (R t) v)
      (by positivity) ?_ (by positivity) (fun t ht => ?_) fun t ht => P.Pr_fails_le hδ hS hlabel ht)
    · exact fun ω hω => (hwrong ω hω).2
    · rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ P.q := by exact_mod_cast NeZero.one_le
      linarith
    · have h := P.test.le_Pr_catches ht (Pf t) (D t)
      rw [← Pr_uniform_eval i.opp] at h
      exact h
  · refine le_trans (Pr_mono (t := ∅) _ fun ω hω => hlabel (hwrong ω hω).1) ?_
    rw [Pr_empty]
    have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (NeZero.pos P.q)
    have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
    positivity

end OneBatch

end TrulyConcurrentDebate
