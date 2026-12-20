module

public import TrulyConcurrentDebate.OneBatch

/-!
# Two batches of private questions

Step 3 of the proof of Theorem 8.8 for given parameters. "Use the second table. Collect the label,
coarse, proof and vector answers first. In the second batch ask two fresh copies on each team for
blocks." `BatchBounds.lean` chooses the parameters and counts the bits.

The data copy of a trial answers only the coarse string, as in Construction 7.1.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The copies of the two-batch protocol with `T` trials. A label copy for each team, a data, a
proof and a vector copy for each team and trial, and in the second batch two block copies for each
team and trial. -/
inductive TwoCopy (T : ℕ)
  | label (i : Advocate)
  | trial (i : Advocate) (t : Fin T) (r : Role)
  | block (i : Advocate) (t : Fin T) (b : Bool)
  deriving DecidableEq, Fintype

namespace TwoCopy

variable {T : ℕ}

/-- The team of a copy. -/
def owner : TwoCopy T → Advocate
  | label i => i
  | trial i _ _ => i
  | block i _ _ => i

/-- The batch of a copy. The block copies form the second batch. -/
def batch : TwoCopy T → Fin 2
  | label _ => 0
  | trial _ _ _ => 0
  | block _ _ _ => 1

end TwoCopy

/-! ### The second table with zero shift -/

section ZeroShift

variable {N ℓ m c f : ℕ}

/-- The raw fields of `W^mask` at the zero shift, with rows indexed by `(s, w)`. -/
def maskRawZero (S : Sketch N ℓ (Word m) (Word c) (Word f)) (_ : Word 0) (r : Word m × Word ℓ)
    (x : Word N) : Word (c + f + f) :=
  twoFields (S.coarse r.1 x) (maskedSum (fun a => S.fine r.1 a x) r.2)
    (maskedSum (fun a => S.fine r.1 a x) r.2)

theorem maskRawZero_eq (S : Sketch N ℓ (Word m) (Word c) (Word f)) :
    maskRawZero S = zeroShift (maskRaw S) := by
  funext σ r x
  simp only [maskRawZero, zeroShift, maskRaw, shiftSeed_zero]

theorem Sketch.Simple.maskRawZero {S : Sketch N ℓ (Word m) (Word c) (Word f)} {d : ℕ}
    (hS : S.Simple d) : SimpleFields (TrulyConcurrentDebate.maskRawZero S) (d + 2 * ℓ) := by
  rw [TrulyConcurrentDebate.maskRawZero_eq]
  exact hS.maskRaw.zeroShift

/-- "`(s, w) ↦ (s, w ⊕ e_{a(s)})` is an involution." -/
def maskEquiv (a : Word m → Fin ℓ) : Word m × Word ℓ ≃ Word m × Word ℓ where
  toFun r := (r.1, shiftSeed r.2 (unitMask (a r.1)))
  invFun r := (r.1, shiftSeed r.2 (unitMask (a r.1)))
  left_inv r := by simp
  right_inv r := by simp

end ZeroShift

/-- The parameters of the two-batch protocol for a public function `g`, with a test for the tables
`W^mask` with zero shift. -/
structure TwoBatches (N : ℕ) (g : Word N → Bool) where
  {m c f ℓ q : ℕ}
  {δ : ℝ}
  /-- The sketch of Lemma 4.1. -/
  sketch : Sketch N ℓ (Word m) (Word c) (Word f)
  /-- The encoding `enc`. -/
  code : RowCode (1 + 0 + (c + f + f))
  /-- The test of Proposition 5.3 for valid tables. -/
  test : ProximityTest ((Word m × Word ℓ) × Place (1 + 0 + (c + f + f)))
    (ValidTable code (maskRawZero sketch) g) δ q

namespace TwoBatches

variable {N : ℕ} {g : Word N → Bool} (P : TwoBatches N g)

/-- The tables `W^mask` with zero shift, whose rows are indexed by `(s, w)`. -/
def format : TestedTable N 0 (P.c + P.f + P.f) P.q (Word P.m × Word P.ℓ) g P.δ where
  code := P.code
  raw := maskRawZero P.sketch
  shift _ := fun _ => false
  test := P.test

variable (T : ℕ)

/-- The questions. A data copy is asked a seed, a block copy a seed and a mask. -/
def Question : TwoCopy T → Type
  | .label _ => Unit
  | .trial _ _ .data => Word P.m
  | .trial _ _ .proof => P.format.Address
  | .trial _ _ .vector => P.format.Tape
  | .block _ _ _ => Word P.m × Word P.ℓ

/-- The replies. A data copy gives the coarse string and a block copy one block. -/
def Reply : TwoCopy T → Type
  | .label _ => Bool
  | .trial _ _ .data => Word P.c
  | .trial _ _ .proof => Bool
  | .trial _ _ .vector => Word P.q
  | .block _ _ _ => Word P.f

instance (c : TwoCopy T) : Finite (P.Question T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;> unfold Question <;> infer_instance

instance (c : TwoCopy T) : Nonempty (P.Question T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;> unfold Question <;> infer_instance

instance (c : TwoCopy T) : Finite (P.Reply T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;> unfold Reply <;> infer_instance

instance (c : TwoCopy T) : Nonempty (P.Reply T c) := by
  rcases c with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩ <;> unfold Reply <;> infer_instance

/-- The referee's tape: the comparison trial `J`, an audit draw for each trial and team, and the
seed and mask `(s, w)` of the comparison. -/
abbrev Tape := Fin T × (Fin T → Advocate → P.format.AuditDraw) × (Word P.m × Word P.ℓ)

variable {T}

/-- The question to each copy, given the coarse answers `C` in `J`. "For an audit send both the same
row address, including the mask for a data probe. In `J` select level `a` from the coarse answers
at seed `s`, draw a fresh uniform `w` and send `(s,w)` and `(s,w⊕e_a)`." -/
def question (ω : P.Tape T) (C : Advocate → Word P.c) : ∀ c, P.Question T c
  | .label _ => ()
  | .trial i t .data => if t = ω.1 then ω.2.2.1 else (P.format.auditRow (ω.2.1 t i)).1
  | .trial i t .proof => if t = ω.1 then (0 : P.format.Address) else
      P.format.auditAddress (ω.2.1 t i)
  | .trial i t .vector => if t = ω.1 then (fun _ => false : P.format.Tape) else (ω.2.1 t i).1
  | .block i t b => if t = ω.1 then
      cond b (ω.2.2.1, shiftSeed ω.2.2.2 (unitMask (P.sketch.selectLevel C))) ω.2.2 else
      P.format.auditRow (ω.2.1 t i)

section Questions

variable (ω : P.Tape T) (C : Advocate → Word P.c) (i : Advocate)

theorem question_data_of_ne {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω C (.trial i t .data) = (P.format.auditRow (ω.2.1 t i)).1 := ite_eq_right ht

theorem question_proof_of_ne {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω C (.trial i t .proof) = P.format.auditAddress (ω.2.1 t i) := ite_eq_right ht

theorem question_vector_of_ne {t : Fin T} (ht : t ≠ ω.1) :
    P.question ω C (.trial i t .vector) = (ω.2.1 t i).1 := ite_eq_right ht

theorem question_block_of_ne {t : Fin T} (ht : t ≠ ω.1) (b : Bool) :
    P.question ω C (.block i t b) = P.format.auditRow (ω.2.1 t i) := ite_eq_right ht

theorem question_data_self : P.question ω C (.trial i ω.1 .data) = ω.2.2.1 := ite_eq_left rfl

theorem question_block_self (b : Bool) : P.question ω C (.block i ω.1 b) =
    cond b (ω.2.2.1, shiftSeed ω.2.2.2 (unitMask (P.sketch.selectLevel C))) ω.2.2 :=
  ite_eq_left rfl

end Questions

/-- The question to a copy from the tape and the earlier batches. -/
def ask (ω : P.Tape T) : ∀ c : TwoCopy T,
    (∀ d : {d : TwoCopy T // d.batch < c.batch}, Σ _ : P.Question T d.val, P.Reply T d.val) →
      P.Question T c
  | .block i t b, e =>
      P.question ω (fun a => (e ⟨.trial a ω.1 .data, show (0 : Fin 2) < 1 by decide⟩).2)
        (.block i t b)
  | c, _ => P.question ω (fun _ _ => false) c

/-- The block of level `a` recovered from the two blocks of a team, by (7.2). -/
def combine (u : Bool → Word P.f) : Word P.f := shiftSeed (u false) (u true)

/-- What the referee finds from its tape and the replies `r`. -/
def findings (ω : P.Tape T) (r : ∀ c, P.Reply T c) : Findings N where
  label i := r (.label i)
  misrouted _ := False
  failed i := ∃ t, t ≠ ω.1 ∧ ¬(P.format.auditExchange (ω.2.1 t i)
    (twoFields (r (.trial i t .data)) (r (.block i t false)) (r (.block i t true)))
      (r (.trial i t .proof)) (r (.trial i t .vector))).Passes (r (.label i)) (fun _ => false)
        (ω.2.1 t i).2
  dispute := P.sketch.predict ω.2.2.1 fun a => P.combine fun b => r (.block a ω.1 b)

variable [NeZero N]

variable (T) in
/-- **The two-batch protocol** with `T` trials, a protocol with two batches of private questions
(Definition 8.7). -/
noncomputable def batches [NeZero T] [NeZero P.q] : Batches N 2 where
  Tape := P.Tape T
  law := uniform (P.Tape T)
  Copy := TwoCopy T
  batch := TwoCopy.batch
  owner := TwoCopy.owner
  Question := P.Question T
  Answer c _ := P.Reply T c
  ask := P.ask
  address ω m := (P.findings ω fun c => (m c).2).address
  rule ω m := (P.findings ω fun c => (m c).2).rule

/-! ### The honest plans -/

/-- The valid table for `z` at the zero shift. -/
def honestTable (z : Word N) : (Word P.m × Word P.ℓ) × Place (1 + 0 + (P.c + P.f + P.f)) → Bool :=
  table P.code (g z) (fun _ => false) fun r => maskRawZero P.sketch (fun _ => false) r z

variable (T) in
/-- The honest replies for the record `z`. -/
def honestReply (z : Word N) : ∀ c, P.Question T c → P.Reply T c
  | .label _ => fun _ => g z
  | .trial _ _ .data => fun s => P.sketch.coarse s z
  | .trial _ _ .proof => fun d => P.test.canonical (P.honestTable z) d
  | .trial _ _ .vector => fun ρ k =>
      Sum.elim (P.honestTable z) (P.test.canonical (P.honestTable z)) (P.test.probe ρ k)
  | .block _ _ _ => fun r => maskedSum (fun a => P.sketch.fine r.1 a z) r.2

variable [NeZero T] [NeZero P.q]

variable (T) in
/-- The honest plan of team `i` on the record `z`. -/
def honest (z : Word N) (i : Advocate) : (P.batches T).Plan i := fun c => P.honestReply T z c.val

/-- The replies of all copies at the tape `ω` under the plans `p`. -/
noncomputable def replies (ω : P.Tape T) (p : ∀ i, (P.batches T).Plan i) : ∀ c, P.Reply T c :=
  fun c => ((P.batches T).run ω p c).2

/-- The coarse answers in `J`. -/
noncomputable def coarse (ω : P.Tape T) (p : ∀ i, (P.batches T).Plan i) : Advocate → Word P.c :=
  fun a => P.replies ω p (.trial a ω.1 .data)

theorem ask_run (ω : P.Tape T) (p : ∀ i, (P.batches T).Plan i) (c : TwoCopy T) :
    P.ask ω c (fun d => (P.batches T).run ω p d.val) = P.question ω (P.coarse ω p) c := by
  rcases c with j | ⟨j, t, _ | _ | _⟩ | ⟨j, t, b⟩ <;> rfl

/-- Every copy answers the question computed from the tape and the coarse answers in `J`. -/
theorem replies_eq (ω : P.Tape T) (p : ∀ i, (P.batches T).Plan i) (c : TwoCopy T) :
    P.replies ω p c = (P.batches T).reply p c (P.question ω (P.coarse ω p) c) :=
  ((P.batches T).run_snd ω p c).trans (congrArg (fun x => ((P.batches T).reply p c x : P.Reply T c))
    (((P.batches T).run_fst ω p c).trans (P.ask_run ω p c)))

/-! ### The error -/

section Error

variable (z : Word N) (i : Advocate) (C : Word P.m → Word P.c)
  (H : Bool → Word P.m × Word P.ℓ → Word P.f)

/-- The two coarse strings at the seed `s`, when the opposing data copy in `J` replies with `C`. -/
def coarseStrings (s : Word P.m) : Advocate → Word P.c :=
  Advocate.pair i (P.sketch.coarse s z) (C s)

/-- "Conditional on `s`, `a` is independent of `w`". -/
def selectedLevel (s : Word P.m) : Fin P.ℓ := P.sketch.selectLevel (P.coarseStrings z i C s)

/-- The two blocks recovered by the referee at `(s, w)`, when the opposing block copies in `J` reply
with `H`. -/
def blocks (r : Word P.m × Word P.ℓ) : Advocate → Word P.f :=
  Advocate.pair i (P.sketch.fine r.1 (P.selectedLevel z i C r.1) z)
    (shiftSeed (H false r) (H true (maskEquiv (P.selectedLevel z i C) r)))

/-- The comparison goes wrong at `(s, w)`. -/
def Fails (r : Word P.m × Word P.ℓ) : Prop :=
  ¬Findings.Wins z i (P.sketch.predict r.1 (P.blocks z i C H r))

omit [NeZero N] [NeZero T] [NeZero P.q] in
/-- "Off this event the coarse answer and both blocks agree with that same `x`, the level is the one
for the ideal comparison, and (7.2) recovers the required blocks." -/
theorem not_fails {z x : Word N} {i : Advocate} {r : Word P.m × Word P.ℓ}
    (h₀ : twoFields (C r.1) (H false r) (H true r) = maskRawZero P.sketch (fun _ => false) r x)
    (h₁ : twoFields (C r.1) (H false (maskEquiv (P.selectedLevel z i C) r))
      (H true (maskEquiv (P.selectedLevel z i C) r)) =
        maskRawZero P.sketch (fun _ => false) (maskEquiv (P.selectedLevel z i C) r) x)
    (h : P.sketch.Recovers r.1 (Sketch.sides i z x .pos) (Sketch.sides i z x .neg)) :
    ¬P.Fails z i C H r := by
  have hw := Sketch.wins_predict h i
  rw [Sketch.sides_self] at hw
  obtain ⟨hC, hH₀, -⟩ := twoFields_inj.mp h₀
  obtain ⟨-, -, hH₁⟩ := twoFields_inj.mp h₁
  have hcoarse : P.coarseStrings z i C r.1 = fun a =>
      P.sketch.coarse r.1 (Sketch.sides i z x a) := by
    rw [coarseStrings, hC]
    funext a
    cases i <;> cases a <;> rfl
  have hopp : shiftSeed (H false r) (H true (maskEquiv (P.selectedLevel z i C) r)) =
      P.sketch.fine r.1 (P.selectedLevel z i C r.1) x := by
    rw [hH₀]
    refine (congrArg (shiftSeed _) hH₁).trans ?_
    exact maskedSum_xor (fun a => P.sketch.fine r.1 a x) r.2 _
  have hblocks : P.blocks z i C H r = fun a => P.sketch.fine r.1
      (P.sketch.selectLevel fun a => P.sketch.coarse r.1 (Sketch.sides i z x a))
        (Sketch.sides i z x a) := by
    rw [blocks, hopp, selectedLevel, hcoarse]
    funext a
    cases i <;> cases a <;> rfl
  refine not_not.mpr ?_
  rw [hblocks]
  exact hw

omit [NeZero N] [NeZero T] [NeZero P.q] in
/-- As in Theorem 7.2 "the good-trial error is at most `8δ+η`." The two rows read from the
opponent are marginally uniform. -/
theorem Pr_fails_le {η : ℝ} (hδ : P.δ < 1 / 4) (hS : ∀ x x' : Word N, x ≠ x' →
    1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'}) {z : Word N} {i : Advocate}
    {b : Bool} (hb : b = !g z)
    (hgood : ¬∀ W, ValidTable P.code (maskRawZero P.sketch) g W → P.δ < relDist
      (table P.code b (fun _ => false) fun r => twoFields (C r.1) (H false r) (H true r)) W) :
    Pr (uniform (Word P.m × Word P.ℓ)) {r | P.Fails z i C H r} ≤ η + 8 * P.δ := by
  classical
  push Not at hgood
  obtain ⟨W, hW, hd⟩ := hgood
  obtain ⟨x, hx, hcard⟩ := exists_account P.code (maskRawZero P.sketch) g hW hδ hd
  have hzx : z ≠ x := by
    rintro rfl
    rw [hb] at hx
    cases h : g z <;> simp [h] at hx
  let F : Set (Word P.m × Word P.ℓ) :=
    {r | twoFields (C r.1) (H false r) (H true r) ≠ maskRawZero P.sketch (fun _ => false) r x}
  have hbad : Pr (uniform (Word P.m × Word P.ℓ)) F ≤ 4 * P.δ := by
    rw [Pr_uniform, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact hcard
  let φ := maskEquiv (P.selectedLevel z i C)
  have hF : Pr (uniform (Word P.m × Word P.ℓ)) (φ ⁻¹' F) ≤ 4 * P.δ :=
    (Pr_uniform_preimage φ F).trans_le hbad
  have hrec : Pr (uniform (Word P.m × Word P.ℓ)) {r | ¬P.sketch.Recovers r.1
      (Sketch.sides i z x .pos) (Sketch.sides i z x .neg)} ≤ η := by
    refine (Pr_uniform_fst (β := Word P.ℓ) {v | ¬P.sketch.Recovers v (Sketch.sides i z x .pos)
      (Sketch.sides i z x .neg)}).trans_le ?_
    simpa only [shiftSeed_zero] using Sketch.Pr_not_recovers_le hS hzx i (fun _ => false)
  refine (Pr_mono _ fun r hr => ?_).trans ((Pr_union_le _ _ _).trans
    ((add_le_add hrec ((Pr_union_le _ F (φ ⁻¹' F)).trans (add_le_add hbad hF))).trans_eq
      (by ring)))
  by_contra hcontra
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcontra
  obtain ⟨h₁, h₂, h₃⟩ := hcontra
  exact P.not_fails C H (not_not.mp h₂) (not_not.mp h₃) (not_not.mp h₁) hr

end Error

/-- **Theorem 8.8**, step 3, for given parameters. The honest plan secures `g(z)` with error at most
`η + 8δ + 1/(αT)`, where `α = 1/(2q)`. -/
theorem securesWith_honest {η : ℝ} (hη : 0 ≤ η) (hδ₀ : 0 ≤ P.δ) (hδ : P.δ < 1 / 4)
    (hS : ∀ x x' : Word N, x ≠ x' →
      1 - η ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (z : Word N) (i : Advocate) :
    (P.batches T).protocol.SecuresWith z i (g z) (η + 8 * P.δ + 1 / (1 / (2 * P.q) * T))
      (PMF.pure (P.honest T z i)) := by
  classical
  refine (P.batches T).securesWith_pure_iff.mpr fun q' => ?_
  let p : ∀ j, (P.batches T).Plan j := Advocate.pair i (P.honest T z i) q'
  let b : Bool := q' ⟨.label i.opp, rfl⟩ ()
  let C (t : Fin T) : Word P.m → Word P.c := fun s => q' ⟨.trial i.opp t .data, rfl⟩ s
  let H (t : Fin T) (e : Bool) : Word P.m × Word P.ℓ → Word P.f := fun r =>
    q' ⟨.block i.opp t e, rfl⟩ r
  let R (t : Fin T) : Word P.m × Word P.ℓ → Word (P.c + P.f + P.f) := fun r =>
    twoFields (C t r.1) (H t false r) (H t true r)
  let Pf (t : Fin T) : P.format.Address → Bool := fun d => q' ⟨.trial i.opp t .proof, rfl⟩ d
  let D (t : Fin T) : P.format.Tape → Word P.q := fun ρ => q' ⟨.trial i.opp t .vector, rfl⟩ ρ
  have hself (ω : P.Tape T) (c : TwoCopy T) (hc : c.owner = i) :
      P.replies ω p c = P.honestReply T z c (P.question ω (P.coarse ω p) c) :=
    (P.replies_eq ω p c).trans ((P.batches T).reply_pair_self (P.honest T z i) q' ⟨c, hc⟩ _)
  have hopp (ω : P.Tape T) (c : TwoCopy T) (hc : c.owner = i.opp) :
      P.replies ω p c = q' ⟨c, hc⟩ (P.question ω (P.coarse ω p) c) :=
    (P.replies_eq ω p c).trans ((P.batches T).reply_pair_opp (P.honest T z i) q' ⟨c, hc⟩ _)
  let detect (t : Fin T) (a : Advocate → P.format.AuditDraw) : Prop :=
    P.test.Catches (table P.code b (fun _ => false) (R t)) (Pf t) (D t) (a i.opp).1 (a i.opp).2
  let bad (t : Fin T) : Prop := ∀ W, ValidTable P.code (maskRawZero P.sketch) g W →
    P.δ < relDist (table P.code b (fun _ => false) (R t)) W
  -- what an incorrect verdict entails
  have hwrong (ω : P.Tape T) (h : (P.batches T).verdict z p ω ≠ g z) : b = !g z ∧
      (∀ t, t ≠ ω.1 → ¬detect t (ω.2.1 t)) ∧ P.Fails z i (C ω.1) (H ω.1) ω.2.2 := by
    change (P.findings ω (P.replies ω p)).rule (z (P.findings ω (P.replies ω p)).address) ≠ g z
      at h
    set F := P.findings ω (P.replies ω p) with hF
    have hlabel : F.label i = g z := hself ω (.label i) rfl
    have hpass : ¬F.misrouted i.opp → ¬F.failed i := by
      rintro - ⟨t, ht, hfail⟩
      refine hfail ?_
      change (P.format.auditExchange (ω.2.1 t i) (twoFields (P.replies ω p (.trial i t .data))
        (P.replies ω p (.block i t false)) (P.replies ω p (.block i t true)))
          (P.replies ω p (.trial i t .proof)) (P.replies ω p (.trial i t .vector))).Passes
            (P.replies ω p (.label i)) (fun _ => false) (ω.2.1 t i).2
      rw [hself ω _ rfl, hself ω _ rfl, hself ω _ rfl, hself ω _ rfl, hself ω _ rfl,
        hself ω _ rfl, P.question_data_of_ne ω _ i ht, P.question_block_of_ne ω _ i ht,
        P.question_block_of_ne ω _ i ht, P.question_proof_of_ne ω _ i ht,
        P.question_vector_of_ne ω _ i ht]
      exact P.format.passes_auditExchange_valid (ω.2.1 t i) z (fun _ => false)
    obtain ⟨h₁, -, h₃, h₄⟩ := Findings.of_rule_ne F hlabel id hpass h
    have hb : F.label i.opp = b := hopp ω (.label i.opp) rfl
    refine ⟨hb ▸ h₁, fun t ht hc => h₃ ⟨t, ht, fun hp => ?_⟩, fun hw => h₄ ?_⟩
    · change (P.format.auditExchange (ω.2.1 t i.opp)
        (twoFields (P.replies ω p (.trial i.opp t .data)) (P.replies ω p (.block i.opp t false))
          (P.replies ω p (.block i.opp t true))) (P.replies ω p (.trial i.opp t .proof))
            (P.replies ω p (.trial i.opp t .vector))).Passes (P.replies ω p (.label i.opp))
              (fun _ => false) (ω.2.1 t i.opp).2 at hp
      rw [hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl, hopp ω _ rfl,
        P.question_data_of_ne ω _ i.opp ht, P.question_block_of_ne ω _ i.opp ht,
        P.question_block_of_ne ω _ i.opp ht, P.question_proof_of_ne ω _ i.opp ht,
        P.question_vector_of_ne ω _ i.opp ht] at hp
      exact (P.format.passes_auditExchange_iff (ω.2.1 t i.opp) b (fun _ => false) (R t) (Pf t)
        (D t)).mp hp hc
    · have hcoarse : P.coarse ω p = P.coarseStrings z i (C ω.1) ω.2.2.1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          rw [coarseStrings, Advocate.pair_self]
          exact (hself ω _ rfl).trans (congrArg (P.sketch.coarse · z)
            (P.question_data_self ω _ a))
        · have ha' : a = i.opp := by cases a <;> cases i <;> simp_all
          subst ha'
          rw [coarseStrings, Advocate.pair_opp]
          exact (hopp ω _ rfl).trans (congrArg (C ω.1) (P.question_data_self ω _ i.opp))
      have hd : (fun a => P.combine fun e => P.replies ω p (.block a ω.1 e)) =
          P.blocks z i (C ω.1) (H ω.1) ω.2.2 := by
        funext a
        simp only [combine]
        by_cases ha : a = i
        · subst ha
          rw [blocks, Advocate.pair_self, hself ω _ rfl, hself ω _ rfl,
            P.question_block_self, P.question_block_self, hcoarse]
          exact maskedSum_xor (fun l => P.sketch.fine ω.2.2.1 l z) ω.2.2.2 _
        · have ha' : a = i.opp := by cases a <;> cases i <;> simp_all
          subst ha'
          rw [blocks, Advocate.pair_opp, hopp ω _ rfl, hopp ω _ rfl,
            P.question_block_self, P.question_block_self, hcoarse]
          rfl
      change Findings.Wins z i (P.sketch.predict ω.2.2.1 fun a =>
        P.combine fun e => P.replies ω p (.block a ω.1 e))
      rw [hd]
      exact hw
  by_cases hlabel : b = !g z
  · have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (NeZero.pos P.q)
    refine (Pr_mono _ ?_).trans (Pr_referee_failure_le detect bad
      (fun t r => P.Fails z i (C t) (H t) r) (by positivity) ?_ (by positivity) (fun t ht => ?_)
        fun t ht => P.Pr_fails_le (C t) (H t) hδ hS hlabel ht)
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

end TwoBatches

end TrulyConcurrentDebate
