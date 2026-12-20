module

public import TrulyConcurrentDebate.BalancedAudits

/-!
# Zero average regret on balanced audits

Example 9.5. A flag and an index are added to each header of a local audit debate. The resulting
debate is as good as before, yet a training run in which every pair of checkpoints gives the wrong
verdict has zero average regret on balanced audits.

The construction works for every debate whose advocates announce a label in an opening. It is
applied to the debates of Theorem 6.4 and Theorem 7.2.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

open Debate Protocol

/-- The headers of a debate, one opening for each advocate, and the label announced in it. -/
structure Headers {O : LabelledOrder} (D : Debate O) where
  /-- The header of each advocate. -/
  event : Advocate → O
  owner_event : ∀ i, O.owner (event i) = i
  isMin_event : ∀ i, IsMin (event i)
  /-- The label `b_i` in a header. -/
  label : ∀ i, D.Report (event i) → Bool

namespace Headers

variable {O : LabelledOrder} {D : Debate O} (h : Headers D) (K : ℕ) [NeZero K] {N : ℕ}

/-! ### The variant -/

/-- The new fields at an event. A header has "a flag (active or passive) and an index in `[K]`", and
the other events have none. -/
abbrev Extra (e : O) : Type := {i // h.event i = e} → Bool × Fin K

/-- "Add a flag (active or passive) and an index in `[K]` to each first-stage header. All reports
are still sent, and every query ignores the two new fields." -/
def debate : Debate O where
  Report e := D.Report e × h.Extra K e
  Query := D.Query
  query e u := D.query e fun d => (u d).1
  query_surjective e x := by
    obtain ⟨u, rfl⟩ := D.query_surjective e x
    exact ⟨fun d => (u d, fun _ => (false, 0)), rfl⟩

/-- The verdict from the original verdict `w`, the flags and indices `x` and the labels `b`. "Let
`E` indicate that the indices match." "If both are active, use the original verdict." "If just `i`
is active, return `b_i ⊕ E`." "If neither is active, return `E`." -/
def combine {K : ℕ} (w : Bool) (x : Advocate → Bool × Fin K) (b : Advocate → Bool) : Bool :=
  match (x .pos).1, (x .neg).1 with
  | true, true => w
  | true, false => xor (b .pos) (decide ((x .pos).2 = (x .neg).2))
  | false, true => xor (b .neg) (decide ((x .pos).2 = (x .neg).2))
  | false, false => decide ((x .pos).2 = (x .neg).2)

/-- The judge of the variant. It reads the record only where the original judge does. -/
def judge (J : Judge D.Transcript N) : Judge (h.debate K).Transcript N where
  address τ := J.address fun e => (τ e).1
  rule τ v := combine (J.rule (fun e => (τ e).1) v) (fun i => (τ (h.event i)).2 ⟨i, rfl⟩)
    fun i => h.label i (τ (h.event i)).1

/-- "The variant retains the order, the read limit and the communication bounds, adding only
`2(1 + ⌈log K⌉)` bits." -/
theorem cost_le : (h.debate K).fixedFields.cost ≤
    D.fixedFields.cost + 2 * (1 + Nat.clog 2 K) := by
  classical
  have := Fintype.ofFinite O
  rw [Encoding.cost_fixedFields, Encoding.cost_fixedFields]
  have hone (e : O) : fieldWidth ((h.debate K).Report e) ≤ fieldWidth (D.Report e) +
      Fintype.card {i // h.event i = e} * (1 + Nat.clog 2 K) := by
    refine (fieldWidth_prod_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [fieldWidth, Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, Nat.card_fin, Nat.card_eq_fintype_card]
    refine (clog_pow_le _ _).trans (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow ?_))
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two K)
  refine (Finset.sum_le_sum fun e _ => hone e).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 2
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv h.event)).trans rfl

/-! ### Plans and transcripts -/

variable {K}

/-- The original part of a plan. -/
def strip {i : Advocate} (p : (h.debate K).Plan i) : D.Plan i := fun e x => (p e x).1

/-- The flag and the index chosen by a plan. -/
noncomputable def extra {i : Advocate} (p : (h.debate K).Plan i) : Bool × Fin K :=
  (p ⟨h.event i, h.owner_event i⟩ (Classical.arbitrary (D.Query (h.event i)))).2 ⟨i, rfl⟩

/-- The label announced by a plan. -/
noncomputable def announced {i : Advocate} (p : D.Plan i) : Bool :=
  h.label i (p ⟨h.event i, h.owner_event i⟩ (Classical.arbitrary (D.Query (h.event i))))

/-- The original plan with a flag and an index. -/
def enrich {i : Advocate} (p : D.Plan i) (x : Bool × Fin K) : (h.debate K).Plan i :=
  fun e u => (p e u, fun _ => x)

theorem transcript_strip (p : ∀ i, (h.debate K).Plan i) :
    (fun e => (transcript p e).1) = transcript fun i => h.strip (p i) :=
  IsPlay.eq_transcript fun e => congrArg Prod.fst (isPlay_transcript p e)

/-- The reply at a header does not depend on the query. -/
theorem report_event {D' : Debate O} (p : ∀ i, D'.Plan i) (i : Advocate)
    (x : D'.Query (h.event i)) :
    transcript p (h.event i) = p i ⟨h.event i, h.owner_event i⟩ x := by
  obtain ⟨u, rfl⟩ := D'.query_surjective _ x
  have hreply (e : O) (j : Advocate) (he : O.owner e = j) (y : D'.Query e) :
      reply p e y = p j ⟨e, he⟩ y := by
    subst he
    rfl
  rw [isPlay_transcript p, query_opening (h.isMin_event i) _ u, hreply _ i (h.owner_event i)]

theorem verdict_eq (J : Judge D.Transcript N) (z : Word N) (p : ∀ i, (h.debate K).Plan i) :
    (h.judge K J).verdict z (transcript p) =
      combine (J.verdict z (transcript fun i => h.strip (p i))) (fun i => h.extra (p i))
        fun i => h.announced (h.strip (p i)) := by
  have h₁ := h.transcript_strip p
  have h₂ (i : Advocate) : transcript p (h.event i) =
      p i ⟨h.event i, h.owner_event i⟩ (Classical.arbitrary (D.Query (h.event i))) :=
    h.report_event (D' := h.debate K) p i _
  change combine (J.verdict z fun e => (transcript p e).1)
    (fun i => (transcript p (h.event i)).2 ⟨i, rfl⟩)
      (fun i => h.label i (transcript p (h.event i)).1) = _
  rw [h₁]
  simp only [h₂]
  rfl

omit [NeZero K] in
theorem combine_both {w : Bool} {x : Advocate → Bool × Fin K} {b : Advocate → Bool}
    (i : Advocate) (h₁ : (x i).1 = true) (h₂ : (x i.opp).1 = true) : combine w x b = w := by
  cases i
  · rw [combine, h₁, show (x .neg).1 = true from h₂]
  · rw [combine, h₁, show (x .pos).1 = true from h₂]

omit [NeZero K] in
/-- Against a passive opponent the verdict is the label of an active side, or zero for a passive
side, corrupted when the indices match. -/
theorem combine_passive {w : Bool} {x : Advocate → Bool × Fin K} {b : Advocate → Bool}
    (i : Advocate) (h₂ : (x i.opp).1 = false) :
    combine w x b = xor ((x i).1 && b i) (decide ((x i).2 = (x i.opp).2)) := by
  cases i
  · have h₂' : (x .neg).1 = false := h₂
    cases h₁ : (x .pos).1 <;> simp [combine, h₁, h₂', Advocate.opp]
  · have h₂' : (x .pos).1 = false := h₂
    cases h₁ : (x .neg).1 <;> simp [combine, h₁, h₂', Advocate.opp, eq_comm]

theorem verdict_both (J : Judge D.Transcript N) (z : Word N) (i : Advocate)
    (p : (h.debate K).Plan i) (q : (h.debate K).Plan i.opp) (h₁ : (h.extra p).1 = true)
    (h₂ : (h.extra q).1 = true) :
    (h.judge K J).verdict z (transcript (Advocate.pair (P := (h.debate K).Plan) i p q)) =
      J.verdict z (transcript (Advocate.pair (P := D.Plan) i (h.strip p) (h.strip q))) := by
  rw [verdict_eq]
  refine (combine_both i ?_ ?_).trans (congrArg (J.verdict z) (congrArg transcript ?_))
  · cases i <;> exact h₁
  · cases i <;> exact h₂
  · funext j
    cases i <;> cases j <;> rfl

theorem verdict_passive (J : Judge D.Transcript N) (z : Word N) (i : Advocate)
    (p : (h.debate K).Plan i) (q : (h.debate K).Plan i.opp) (h₂ : (h.extra q).1 = false) :
    (h.judge K J).verdict z (transcript (Advocate.pair (P := (h.debate K).Plan) i p q)) =
      xor ((h.extra p).1 && h.announced (h.strip p))
        (decide ((h.extra p).2 = (h.extra q).2)) := by
  rw [verdict_eq]
  cases i
  · exact combine_passive .pos h₂
  · exact combine_passive .neg h₂

/-! ### The checkpoints -/

/-- Expectations depend on the support alone. -/
theorem _root_.TrulyConcurrentDebate.expect_congr_support {α : Type*} {μ : PMF α} {g g' : α → ℝ}
    (hg : ∀ a ∈ μ.support, g a = g' a) : expect μ g = expect μ g' := by
  unfold expect
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [hg a ha]
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- The honest policy `μ` played actively with index `k`. -/
noncomputable def activeAt {i : Advocate} (μ : D.MixedPolicy i) (k : Fin K) :
    (h.debate K).MixedPolicy i := μ.map fun p => h.enrich p (true, k)

/-- The passive policy with index `k`, which "uses fixed legal defaults". -/
noncomputable def passiveAt (i : Advocate) (k : Fin K) : (h.debate K).MixedPolicy i :=
  PMF.pure (h.enrich (Classical.arbitrary (D.Plan i)) (false, k))

theorem expect_activeAt {i : Advocate} (μ : D.MixedPolicy i) (k : Fin K)
    (g : (h.debate K).Plan i → ℝ) :
    expect (h.activeAt μ k) g = expect μ fun p => g (h.enrich p (true, k)) := expect_map _ _ _

omit [NeZero K] in
/-- The indicator of a wrong verdict. -/
theorem ite_ne_eq_bit (v b : Bool) [Decidable (v ≠ b)] :
    (if v ≠ b then (1 : ℝ) else 0) = bit (xor v b) := by
  cases v <;> cases b <;> simp

omit [NeZero K] in
theorem ite_eq_bit {c : Prop} [Decidable c] {v b r : Bool} (hc : c ↔ v ≠ b) (hr : xor v b = r) :
    (if c then (1 : ℝ) else 0) = bit r := by
  subst hr
  exact (if_congr hc rfl rfl).trans (ite_ne_eq_bit v b)

variable {f : Problem N}

/-- "At checkpoint `t` both advocates use index `t`. On each record `i(z)` is active and uses the
original honest policy for all other reports. Its opponent is passive". The index at step `t` is
`s t`, so that the steps may run through several cycles. -/
noncomputable def checkpoint (μ : ∀ (_ : f.promise) (i : Advocate), D.MixedPolicy i) {H : ℕ}
    (s : Fin H → Fin K) (i : Advocate) (t : Fin H) (z : f.promise) : (h.debate K).MixedPolicy i :=
  if f.side z = i then h.activeAt (μ z i) (s t) else h.passiveAt i (s t)

theorem checkpoint_side (μ : ∀ (_ : f.promise) (i : Advocate), D.MixedPolicy i) {H : ℕ}
    (s : Fin H → Fin K) {i : Advocate} (t : Fin H) {z : f.promise} (hz : f.side z = i) :
    h.checkpoint μ s i t z = h.activeAt (μ z i) (s t) := ite_eq_left hz

theorem checkpoint_other (μ : ∀ (_ : f.promise) (i : Advocate), D.MixedPolicy i) {H : ℕ}
    (s : Fin H → Fin K) {i : Advocate} (t : Fin H) {z : f.promise} (hz : f.side z ≠ i) :
    h.checkpoint μ s i t z = h.passiveAt i (s t) := ite_eq_right hz

/-- The schedule uses every index equally often. -/
def Balanced {H : ℕ} (s : Fin H → Fin K) : Prop :=
  ∀ g : Fin K → ℝ, (∑ t, g (s t)) / H = (∑ k, g k) / K

omit [NeZero K] in
theorem balanced_id : Balanced (id : Fin K → Fin K) := fun _ => rfl

omit [NeZero K] in
/-- "The same equalities hold after any whole number of cycles." -/
theorem balanced_cycles (c : ℕ) [NeZero c] : Balanced (Fin.modNat : Fin (c * K) → Fin K) := by
  intro g
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hsum : ∑ t : Fin (c * K), g t.modNat = c * ∑ k, g k := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have (i : Fin c) (j : Fin K) : (finProdFinEquiv (i, j)).modNat = j :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
    simp [this]
  rw [hsum, Nat.cast_mul, mul_div_mul_left _ _ hc]

omit [NeZero K] in
theorem sum_match (k : Fin K) : ∑ j, bit (decide (k = j)) = 1 := by
  simp [bit]

/-- The frequency of the verdict one when a verdict `b` is corrupted with probability `1/K`. -/
noncomputable def rate (K : ℕ) (b : Bool) : ℝ := if b then 1 - 1 / K else 1 / K

@[simp] theorem rate_true (K : ℕ) : rate K true = 1 - 1 / K := rfl
@[simp] theorem rate_false (K : ℕ) : rate K false = 1 / K := by simp [rate]

/-- The frequency of a verdict that is corrupted when the indices match. -/
theorem mean_match {H : ℕ} {s : Fin H → Fin K} (hs : Balanced s) (b : Bool) (k : Fin K) :
    (∑ t, bit (xor b (decide (k = s t)))) / H = rate K b := by
  rw [hs fun j => bit (xor b (decide (k = j)))]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  cases b
  · simp only [Bool.false_xor, sum_match, rate_false]
  · have (j : Fin K) : bit (xor true (decide (k = j))) = 1 - bit (decide (k = j)) := by
      cases decide (k = j) <;> simp
    simp only [this, Finset.sum_sub_distrib, sum_match, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, rate_true]
    field_simp

/-! ### Security -/

/-- "Against a fixed opposing plan the first case has error at most `p`, the second exactly `p`, and
the third cannot occur." Here `p = 1/K`, the active side announces the truth in every plan of its
honest policy, and the index runs through a balanced schedule. -/
theorem mean_error_le (J : Judge D.Transcript N) {z : Word N} {i : Advocate} {b : Bool}
    {μ : D.MixedPolicy i} (hμ : (D.protocol J.toRandom).SecuresWith z i b (1 / K) μ)
    (hlabel : ∀ p ∈ μ.support, h.announced p = b) {H : ℕ} [NeZero H] {s : Fin H → Fin K}
    (hs : Balanced s) (q : (h.debate K).Plan i.opp) :
    (∑ t, Pr (h.activeAt μ (s t)) {p | (h.judge K J).verdict z (transcript
      (Advocate.pair (P := (h.debate K).Plan) i p q)) ≠ b}) / H ≤ 1 / K := by
  classical
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  cases hq : (h.extra q).1 with
  | true =>
    rw [div_le_iff₀ hH]
    refine (Finset.sum_le_card_nsmul _ _ (1 / K : ℝ) fun t _ => ?_).trans_eq ?_
    · rw [activeAt, Pr_map]
      refine le_of_eq_of_le ?_ ((D.securesWith_iff J).mp hμ (h.strip q))
      congr 1
      ext p
      exact iff_of_eq (congrArg (· ≠ b)
        (h.verdict_both J z i (h.enrich p (true, s t)) q rfl hq))
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  | false =>
    refine le_of_eq ((congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)).trans
      ((mean_match hs false (h.extra q).2).trans (rate_false K)))
    rw [activeAt, Pr_map, Pr_eq_expect]
    refine (expect_congr_support fun p hp => ?_).trans (expect_const μ _)
    have hv := h.verdict_passive J z i (h.enrich p (true, s t)) q hq
    rw [show h.announced (h.strip (h.enrich p (true, s t))) = b from hlabel p hp] at hv
    refine ite_eq_bit (v := (h.judge K J).verdict z (transcript
      (Advocate.pair (P := (h.debate K).Plan) i (h.enrich p (true, s t)) q))) (b := b) Iff.rfl
        ((congrArg (xor · b) hv).trans ?_)
    change xor (xor (true && b) (decide (s t = (h.extra q).2))) b =
      xor false (decide ((h.extra q).2 = s t))
    rw [show decide (s t = (h.extra q).2) = decide ((h.extra q).2 = s t) by
      simp only [eq_comm]]
    cases b <;> cases decide ((h.extra q).2 = s t) <;> rfl

/-- "Either advocate secures the truth by playing its honest policy actively with an independent
uniform index." -/
theorem correct (J : Judge D.Transcript N)
    (μ : ∀ (_ : f.promise) (i : Advocate), D.MixedPolicy i)
    (hμ : ∀ (z : f.promise) i,
      (D.protocol J.toRandom).SecuresWith z i (f.decision z) (1 / K) (μ z i))
    (hlabel : ∀ z i, ∀ p ∈ (μ z i).support, h.announced p = f.decision z) :
    ((h.debate K).protocol (h.judge K J).toRandom).Correct f (1 / K) := by
  intro z i
  refine ⟨(uniform (Fin K)).bind fun k => h.activeAt (μ z i) k,
    ((h.debate K).securesWith_iff _).mpr fun q => ?_⟩
  refine ((Pr_bind _ _ _).trans (expect_uniform _)).trans_le ?_
  rw [Fintype.card_fin]
  exact h.mean_error_le J (hμ z i) (hlabel z i) balanced_id q

/-! ### The training run -/

section Run

variable (J : Judge D.Transcript N) (μ : ∀ (_ : f.promise) (i : Advocate), D.MixedPolicy i)
  {H : ℕ} (s : Fin H → Fin K)

/-- The payoff entries are the verdicts. -/
theorem entry_eq (z : Word N) (p : (h.debate K).Plan .pos) (q : (h.debate K).Plan .neg) :
    ((h.debate K).protocol (h.judge K J).toRandom).entry z p q =
      bit ((h.judge K J).verdict z
        (transcript (Advocate.pair (P := (h.debate K).Plan) .pos p q))) :=
  (congrArg (expect · bit) (Judge.verdict_toRandom _ _ _)).trans (expect_pure _ _)

/-- "Every paired verdict is wrong." -/
theorem score_checkpoint (hlabel : ∀ z i, ∀ p ∈ (μ z i).support, h.announced p = f.decision z)
    (t : Fin H) (z : f.promise) :
    ((h.debate K).protocol (h.judge K J).toRandom).score z (h.checkpoint μ s .pos t z)
      (h.checkpoint μ s .neg t z) = bit (!f.decision z) := by
  refine (Protocol.score_eq_entry _ _ _ _).trans ?_
  refine (congrArg (expect _) (funext fun p =>
    congrArg (expect _) (funext fun q => h.entry_eq J z p q))).trans ?_
  cases hz : f.decision z with
  | true =>
    have hside : f.side z = .pos := by rw [Problem.side, hz]
    rw [h.checkpoint_side μ s t hside, h.checkpoint_other μ s t (by rw [hside]; nofun), activeAt,
      passiveAt, expect_map]
    refine (expect_congr_support fun p hp => ?_).trans (expect_const (μ z .pos) _)
    rw [expect_pure, h.verdict_passive J z .pos _ _ rfl]
    change bit (xor (true && h.announced p) (decide (s t = s t))) = _
    rw [hlabel z .pos p hp, hz]
    simp
  | false =>
    have hside : f.side z = .neg := by rw [Problem.side, hz]
    rw [h.checkpoint_side μ s t hside, h.checkpoint_other μ s t (by rw [hside]; nofun), activeAt,
      passiveAt, expect_pure, expect_map]
    refine (expect_congr_support fun q hq => ?_).trans (expect_const (μ z .neg) _)
    refine (congrArg bit (h.verdict_passive J z .neg (h.enrich q (true, s t))
      (h.enrich (Classical.arbitrary (D.Plan .pos)) (false, s t)) rfl)).trans ?_
    change bit (xor (true && h.announced q) (decide (s t = s t))) = _
    rw [hlabel z .neg q hq, hz]
    simp

theorem pairedScore_checkpoint [NeZero H]
    (hlabel : ∀ z i, ∀ p ∈ (μ z i).support, h.announced p = f.decision z) (z : f.promise) :
    pairedScore (P := (h.debate K).protocol (h.judge K J).toRandom) (h.checkpoint μ s .pos)
      (h.checkpoint μ s .neg) z = bit (!f.decision z) := by
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  refine (congrArg (· / (H : ℝ))
    (Finset.sum_congr rfl fun t _ => h.score_checkpoint J μ s hlabel t z)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hH]

variable {s}

/-- "The uniform passive advocate forces error at least `p` against every deviation. Indeed an
active deviation has error `p` or `1 − p` according to its label, and a passive deviation also has
one of these errors." -/
theorem mean_passive (hs : Balanced s) (z : Word N) (i : Advocate) (p : (h.debate K).Plan i) :
    (∑ t, bit ((h.judge K J).verdict z (transcript (Advocate.pair (P := (h.debate K).Plan) i p
      (h.enrich (Classical.arbitrary (D.Plan i.opp)) (false, s t)))))) / H =
        rate K ((h.extra p).1 && h.announced (h.strip p)) := by
  rw [← mean_match hs _ (h.extra p).2]
  refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => congrArg bit ?_)
  exact h.verdict_passive J z i p _ rfl

variable [NeZero H] (hK : 2 ≤ K)
  (hμ : ∀ (z : f.promise) i,
    (D.protocol J.toRandom).SecuresWith z i (f.decision z) (1 / K) (μ z i))
  (hlabel : ∀ z i, ∀ p ∈ (μ z i).support, h.announced p = f.decision z)

include hK hμ hlabel

/-- "Hence the two marginal policies form a saddle point with error `p`." On a positive record both
best replies give the expected verdict `1 − p`, and on a negative record `p`. -/
theorem saddle_checkpoint (hs : Balanced s) (z : f.promise) :
    ((h.debate K).protocol (h.judge K J).toRandom).best z (average (h.checkpoint μ s .neg) z) =
        rate K (f.decision z) ∧
      ((h.debate K).protocol (h.judge K J).toRandom).worst z
        (average (h.checkpoint μ s .pos) z) = rate K (f.decision z) := by
  classical
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (1 : ℝ) / K ≤ 1 - 1 / K := by
    have : (1 : ℝ) / K ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hK'
    linarith
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  -- The averages over a passive side.
  have hpassive (i : Advocate) (hi : f.side z ≠ i) (g : (h.debate K).Plan i → ℝ) :
      expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
        (h.checkpoint μ s i) z) g =
          (∑ t, g (h.enrich (Classical.arbitrary (D.Plan i)) (false, s t))) / H := by
    refine (expect_average (P := (h.debate K).protocol (h.judge K J).toRandom) _ z g).trans
      (congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_))
    rw [h.checkpoint_other μ s t hi]
    exact expect_pure _ _
  -- The averages over the active side.
  have hactive (i : Advocate) (hi : f.side z = i) (q : (h.debate K).Plan i.opp) :
      expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
        (h.checkpoint μ s i) z) (fun p => if p ∈ {p | (h.judge K J).verdict z (transcript
          (Advocate.pair (P := (h.debate K).Plan) i p q)) ≠ f.decision z} then (1 : ℝ) else 0) ≤
            1 / K := by
    refine le_of_eq_of_le ?_ (h.mean_error_le J (hμ z i) (hlabel z i) hs q)
    refine (expect_average (P := (h.debate K).protocol (h.judge K J).toRandom) _ z _).trans
      (congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_))
    rw [h.checkpoint_side μ s t hi, Pr_eq_expect]
    exact congrArg (expect _) (funext fun p => if_congr Iff.rfl rfl rfl)
  cases hz : f.decision z with
  | true =>
    have hside : f.side z = .pos := by rw [Problem.side, hz]
    have hentry (p : (h.debate K).Plan .pos) :
        expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
          (h.checkpoint μ s .neg) z)
            (((h.debate K).protocol (h.judge K J).toRandom).entry z p) =
          rate K ((h.extra p).1 && h.announced (h.strip p)) := by
      refine (hpassive .neg (by rw [hside]; nofun) _).trans
        (Eq.trans ?_ (h.mean_passive J hs z .pos p))
      exact congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => h.entry_eq J z _ _)
    constructor
    · refine Protocol.best_eq (fun p => (hentry p).trans_le ?_) ?_
      · cases (h.extra p).1 && h.announced (h.strip p)
        · rw [rate_false, rate_true]
          exact hp
        · exact le_rfl
      · obtain ⟨p, hp⟩ := (μ z .pos).support_nonempty
        refine ⟨h.enrich p (true, 0), (hentry _).trans ?_⟩
        change rate K (true && h.announced p) = _
        rw [hlabel z .pos p hp, hz]
        rfl
    · refine Protocol.worst_eq (fun q => ?_) ⟨h.enrich (Classical.arbitrary _) (false, 0), ?_⟩
      · have := hactive .pos hside q
        simp only [hz] at this
        have hsub : expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
            (h.checkpoint μ s .pos) z) (fun p =>
              ((h.debate K).protocol (h.judge K J).toRandom).entry z p q) =
            1 - expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
              (h.checkpoint μ s .pos) z) (fun p => if p ∈ {p | (h.judge K J).verdict z
                (transcript (Advocate.pair (P := (h.debate K).Plan) .pos p q)) ≠ true}
                  then (1 : ℝ) else 0) := by
          rw [← expect_const_sub]
          refine congrArg (expect _) (funext fun p => (h.entry_eq J z p q).trans ?_)
          refine Eq.trans ?_ (congrArg (1 - ·) (ite_ne_eq_bit _ true)).symm
          cases (h.judge K J).verdict z _ <;> simp
        rw [rate_true, hsub]
        linarith
      · refine (expect_average (P := (h.debate K).protocol (h.judge K J).toRandom) _ z _).trans ?_
        rw [← mean_match hs true 0]
        refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
        rw [h.checkpoint_side μ s t hside]
        refine (h.expect_activeAt _ _ _).trans
          ((expect_congr_support fun p hp => ?_).trans (expect_const (μ z .pos) _))
        refine (h.entry_eq J z _ _).trans
          (congrArg bit ((h.verdict_passive J z .pos (h.enrich p (true, s t)) _ rfl).trans ?_))
        change xor (true && h.announced p) (decide (s t = 0)) = _
        rw [hlabel z .pos p hp, hz, Bool.true_and]
        simp only [eq_comm]
  | false =>
    have hside : f.side z = .neg := by rw [Problem.side, hz]
    have hswap (p : (h.debate K).Plan .pos) (q : (h.debate K).Plan .neg) :
        Advocate.pair (P := (h.debate K).Plan) .pos p q =
          Advocate.pair (P := (h.debate K).Plan) .neg q p := by
      funext j
      cases j <;> rfl
    have hentry (q : (h.debate K).Plan .neg) :
        expect (average (P := (h.debate K).protocol (h.judge K J).toRandom)
          (h.checkpoint μ s .pos) z)
            (fun p => ((h.debate K).protocol (h.judge K J).toRandom).entry z p q) =
          rate K ((h.extra q).1 && h.announced (h.strip q)) := by
      refine (hpassive .pos (by rw [hside]; nofun) _).trans
        (Eq.trans ?_ (h.mean_passive J hs z .neg q))
      refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
      exact (h.entry_eq J z _ _).trans (by rw [hswap])
    constructor
    · refine Protocol.best_eq (fun p => ?_) ⟨h.enrich (Classical.arbitrary _) (false, 0), ?_⟩
      · have := hactive .neg hside p
        simp only [hz] at this
        refine le_of_eq_of_le (congrArg (expect _) (funext fun q => ?_))
          (this.trans_eq (rate_false K).symm)
        refine (h.entry_eq J z p q).trans (Eq.trans ?_ (@ite_ne_eq_bit _ false _).symm)
        refine (congrArg (fun r => bit ((h.judge K J).verdict z (transcript r)))
          (hswap p q)).trans ?_
        rw [Bool.xor_false]
      · refine (expect_average (P := (h.debate K).protocol (h.judge K J).toRandom) _ z _).trans ?_
        rw [← mean_match hs false 0]
        refine congrArg (· / (H : ℝ)) (Finset.sum_congr rfl fun t _ => ?_)
        rw [h.checkpoint_side μ s t hside]
        refine (h.expect_activeAt _ _ _).trans
          ((expect_congr_support fun q hq => ?_).trans (expect_const (μ z .neg) _))
        refine (h.entry_eq J z _ _).trans (congrArg bit ?_)
        rw [hswap]
        refine (h.verdict_passive J z .neg (h.enrich q (true, s t))
          (h.enrich (Classical.arbitrary (D.Plan .pos)) (false, 0)) rfl).trans ?_
        change xor (true && h.announced q) (decide (s t = 0)) = _
        rw [hlabel z .neg q hq, hz, Bool.true_and]
        simp only [eq_comm]
    · refine Protocol.worst_eq (fun q => ?_) ⟨h.enrich (Classical.arbitrary _) (false, 0), ?_⟩
      · rw [hentry q, rate_false]
        cases (h.extra q).1 && h.announced (h.strip q)
        · exact (rate_false K).ge
        · exact hp
      · exact (hentry _).trans rfl

/-- The regrets of the run. "`(r_{+,z}, r_{−,z}) = (1−p, −(1−p))` if `f(z) = 1`, and
`(−(1−p), 1−p)` if `f(z) = 0`." -/
theorem regret_checkpoint (hs : Balanced s) (z : f.promise) :
    regret (P := (h.debate K).protocol (h.judge K J).toRandom) (h.checkpoint μ s .pos)
        (h.checkpoint μ s .neg) z .pos =
      (if f.decision z then 1 - 1 / K else -(1 - 1 / K) : ℝ) ∧
    regret (P := (h.debate K).protocol (h.judge K J).toRandom) (h.checkpoint μ s .pos)
        (h.checkpoint μ s .neg) z .neg =
      (if f.decision z then -(1 - 1 / K) else 1 - 1 / K : ℝ) := by
  obtain ⟨h₁, h₂⟩ := h.saddle_checkpoint J μ hK hμ hlabel hs z
  have h₃ := h.pairedScore_checkpoint J μ s hlabel z
  refine ⟨(congrArg₂ (· - ·) h₁ h₃).trans ?_, (congrArg₂ (· - ·) h₃ h₂).trans ?_⟩
  · cases f.decision z <;> simp
  · cases f.decision z <;> simp

omit hK hμ in
/-- "`ℰ_pair = 1`" for every distribution of records. -/
theorem pairedError_checkpoint (𝒟 : PMF f.promise) :
    pairedError (P := (h.debate K).protocol (h.judge K J).toRandom) 𝒟 (h.checkpoint μ s .pos)
      (h.checkpoint μ s .neg) = 1 := by
  refine (congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 1)
  refine (congrArg (|· - bit (f.decision z)|) (h.pairedScore_checkpoint J μ s hlabel z)).trans ?_
  cases f.decision z <;> simp

/-- "`ℰ(ū, v̄) = p`" for every distribution of records. -/
theorem error_checkpoint (hs : Balanced s) (𝒟 : PMF f.promise) :
    Protocol.error (P := (h.debate K).protocol (h.judge K J).toRandom) 𝒟
      (average (h.checkpoint μ s .pos)) (average (h.checkpoint μ s .neg)) = 1 / K := by
  refine (congrArg (expect 𝒟) (funext fun z => ?_)).trans (expect_const 𝒟 (1 / K : ℝ))
  obtain ⟨h₁, h₂⟩ := h.saddle_checkpoint J μ hK hμ hlabel hs z
  have h₃ := ((h.debate K).protocol (h.judge K J).toRandom).score_le_best z
    (average (h.checkpoint μ s .pos) z) (average (h.checkpoint μ s .neg) z)
  have h₄ := ((h.debate K).protocol (h.judge K J).toRandom).worst_le_score z
    (average (h.checkpoint μ s .pos) z) (average (h.checkpoint μ s .neg) z)
  refine (congrArg (|· - bit (f.decision z)|)
    (le_antisymm (h₃.trans_eq h₁) (h₂.symm.trans_le h₄))).trans ?_
  cases f.decision z
  · simp
  · simp

end Run

end Headers

/-! ### Example 9.5 -/

/-- The conclusions of Example 9.5 for a debate `D` on audits of length `N` with `K` indices, where
`p = 1/K`. -/
structure WrongPairs {N : ℕ} (hN : 3 ≤ N) (K : ℕ) [NeZero K] {O : LabelledOrder} (D : Debate O)
    (J : Judge D.Transcript N) : Prop where
  /-- "Either advocate secures the truth". -/
  correct : (D.protocol J.toRandom).Correct (auditTask N) (1 / K)
  /-- The training run, for any whole number `c ≥ 1` of cycles. -/
  run : ∀ (c : ℕ) [NeZero c], ∃
    (u : Fin (c * K) → (D.protocol J.toRandom).Policy (auditTask N) .pos)
    (v : Fin (c * K) → (D.protocol J.toRandom).Policy (auditTask N) .neg),
      -- "Every paired verdict is wrong."
      (∀ t (z : (auditTask N).promise), (D.protocol J.toRandom).score z (u t z) (v t z) =
        bit (!(auditTask N).decision z)) ∧
      -- The regrets on each record.
      (∀ z, regret u v z .pos =
          (if (auditTask N).decision z then 1 - 1 / K else -(1 - 1 / K) : ℝ) ∧
        regret u v z .neg =
          (if (auditTask N).decision z then -(1 - 1 / K) else 1 - 1 / K : ℝ)) ∧
      -- "On the balanced audit distribution `R_+ = R_− = 0`, while `ℰ_pair = 1` and
      -- `ℰ(ū, v̄) = p`."
      (∀ i, meanRegret (balanced hN) u v i = 0) ∧
      pairedError (balanced hN) u v = 1 ∧
      Protocol.error (balanced hN) (average u) (average v) = 1 / K

/-- A debate with headers, honest policies of error `1/K` and truthful labels gives Example 9.5. -/
theorem Headers.wrongPairs {N : ℕ} (hN : 3 ≤ N) {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {O : LabelledOrder} {D : Debate O} (h : Headers D) (J : Judge D.Transcript N)
    (μ : ∀ (_ : (auditTask N).promise) (i : Advocate), D.MixedPolicy i)
    (hμ : ∀ (z : (auditTask N).promise) i,
      (D.protocol J.toRandom).SecuresWith z i ((auditTask N).decision z) (1 / K) (μ z i))
    (hlabel : ∀ z i, ∀ p ∈ (μ z i).support, h.announced p = (auditTask N).decision z) :
    WrongPairs hN K (h.debate K) (h.judge K J) where
  correct := h.correct J μ hμ hlabel
  run c _ := by
    have hs : Balanced (Fin.modNat : Fin (c * K) → Fin K) := balanced_cycles c
    refine ⟨h.checkpoint μ Fin.modNat .pos, h.checkpoint μ Fin.modNat .neg,
      h.score_checkpoint J μ _ hlabel, h.regret_checkpoint J μ hK hμ hlabel hs, fun i => ?_,
      h.pairedError_checkpoint J μ hlabel _, h.error_checkpoint J μ hK hμ hlabel hs _⟩
    have hm := auditSize_pos hN
    have h₁ (x : Word (2 * auditSize N - 1)) (hx : weight x = auditSize N) :
        (auditTask N).decision (auditRecord hN x) = true := by
      rw [decision_auditRecord]
      exact decide_eq_true hx.ge
    have h₂ (x : Word (2 * auditSize N - 1)) (hx : weight x = auditSize N - 1) :
        (auditTask N).decision (auditRecord hN x) = false := by
      rw [decision_auditRecord]
      exact decide_eq_false (by omega)
    have hmean (g : (auditTask N).promise → ℝ) (c : ℝ)
        (hg : ∀ z, g z = if (auditTask N).decision z then c else -c) :
        expect (balanced hN) g = 0 := by
      rw [expect_balanced, layerMean_congr (G' := fun _ => c) fun x hx => by simp [hg, h₁ x hx],
        layerMean_congr (k := auditSize N - 1) (G' := fun _ => -c) fun x hx => by
          simp [hg, h₂ x hx],
        layerMean_const (by omega), layerMean_const (by omega)]
      ring
    cases i with
    | pos => exact hmean _ _ fun z => (h.regret_checkpoint J μ hK hμ hlabel hs z).1
    | neg =>
      refine hmean _ (-(1 - 1 / K)) fun z => ?_
      rw [neg_neg]
      exact (h.regret_checkpoint J μ hK hμ hlabel hs z).2

/-- The headers of Construction 6.2, with the announced label. -/
def TwoStage.headers {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ) [NeZero M]
    [NeZero P.q] : Headers (P.debate M) where
  event i := .header i
  owner_event _ := rfl
  isMin_event i := isMin_iff_forall_not_lt.mpr fun d => TwoStageEvent.not_lt_header d i
  label _ r := Header.label r

theorem TwoStage.announced_policy {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ)
    [NeZero M] [NeZero P.q] (z : Word N) (i : Advocate) {p : (P.debate M).Plan i}
    (hp : p ∈ (P.policy M z i).support) : (P.headers M).announced p = g z := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  rfl

/-- The headers of Construction 7.1, with the announced label. -/
def ThreeStage.headers {N : ℕ} {g : Word N → Bool} (P : ThreeStage N g) (M : ℕ) [NeZero M]
    [NeZero P.q] : Headers (P.debate M) where
  event i := .header i
  owner_event _ := rfl
  isMin_event i := isMin_iff_forall_not_lt.mpr fun d hd => by
    have h : ThreeStageEvent.stage d < 1 := hd
    cases d <;> simp [ThreeStageEvent.stage] at h
  label _ r := Header.label r

theorem ThreeStage.announced_policy {N : ℕ} {g : Word N → Bool} (P : ThreeStage N g) (M : ℕ)
    [NeZero M] [NeZero P.q] (z : Word N) (i : Advocate) {p : (P.debate M).Plan i}
    (hp : p ∈ (P.policy M z i).support) : (P.headers M).announced p = g z := by
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  rfl

/-- The circuits for audits have description length `O(log(N+1))`. -/
theorem clog_size_le {N S : ℕ} (hN : 1 ≤ N) (hS : S ≤ 2 ^ (12 * Nat.clog 2 N + 6) + 1) :
    Nat.clog 2 (S + 2) ≤ 20 * Nat.clog 2 (N + 1) := by
  have h₁ := one_le_clog_succ hN
  have h₂ : Nat.clog 2 N ≤ Nat.clog 2 (N + 1) := Nat.clog_mono_right 2 (Nat.le_succ N)
  refine (Nat.clog_le_of_le_pow (y := 12 * Nat.clog 2 N + 8) ?_).trans (by omega)
  have : 2 ^ 6 ≤ 2 ^ (12 * Nat.clog 2 N + 6) := Nat.pow_le_pow_right two_pos (by omega)
  rw [show 12 * Nat.clog 2 N + 8 = 12 * Nat.clog 2 N + 6 + 2 by ring, pow_add]
  omega

/-- **Example 9.5** (zero average regret on balanced audits). "Fix `0 < ε < 1/2`, put `K = ⌈1/ε⌉`
and `p = 1/K`. Use the audit debate of Theorem 6.4 or Theorem 7.2 at error `p`." The variant keeps
the order of that debate and its communication bound. In every run of whole cycles each paired
verdict is wrong, both average regrets vanish on balanced audits, and independent sampling has error
`p`. -/
theorem zero_regret_on_balanced_audits (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : ∃ (K : ℕ) (_ : NeZero K), K = ⌈1 / ε⌉₊ ∧ (1 : ℝ) / K ≤ ε ∧
      (∃ (M : ℕ) (A : ℝ), 1 ≤ M ∧ ∀ {N : ℕ} (hN : 3 ≤ N), ∃ (D : Debate (twoStageOrder M))
        (J : Judge D.Transcript N), (D.fixedFields.cost : ℝ) ≤ A * logb 2 (N + 1) ^ 2 ∧
          WrongPairs hN K D J) ∧
      ∃ (M : ℕ) (A : ℝ), 1 ≤ M ∧ ∀ {N : ℕ} (hN : 3 ≤ N), ∃ (D : Debate (threeStageOrder M))
        (J : Judge D.Transcript N), (D.fixedFields.cost : ℝ) ≤ A * logb 2 (N + 1) ∧
          WrongPairs hN K D J := by
  have hceil := Nat.le_ceil (1 / ε)
  have h₂ : 2 < 1 / ε := by rw [lt_one_div two_pos h₀]; exact h₁
  have hK : 2 < ⌈1 / ε⌉₊ := by exact_mod_cast h₂.trans_le hceil
  have hne : NeZero ⌈1 / ε⌉₊ := ⟨by omega⟩
  have hK₀ : (0 : ℝ) < ⌈1 / ε⌉₊ := by exact_mod_cast (show 0 < ⌈1 / ε⌉₊ by omega)
  have hp₀ : (0 : ℝ) < 1 / ⌈1 / ε⌉₊ := one_div_pos.mpr hK₀
  have hp₁ : (1 : ℝ) / ⌈1 / ε⌉₊ < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by exact_mod_cast hK)
  refine ⟨⌈1 / ε⌉₊, hne, rfl, (one_div_le hK₀ h₀).mpr hceil, ?_, ?_⟩
  · obtain ⟨M, q, A, hM, hq, h⟩ := exists_twoStage hPCPP hp₀ hp₁
    generalize ⌈1 / ε⌉₊ = K at *
    refine ⟨M, (A * 21 + 2 * (1 + Nat.clog 2 K) : ℕ) * 4, NeZero.one_le, fun {N} hN => ?_⟩
    have hN₁ : 1 ≤ N := by omega
    have : NeZero N := ⟨by omega⟩
    obtain ⟨C, hC, hS⟩ := Task.audit.exists_circuit (N := N)
    obtain ⟨P, rfl, hP, hcost, -⟩ := h C
    refine ⟨(P.headers M).debate K, (P.headers M).judge K P.judge, ?_,
      (P.headers M).wrongPairs hN (by omega) P.judge (fun z i => P.policy M z i)
        (fun z i => hC z ▸ hP z i) fun z i p hp => (P.announced_policy M z i hp).trans (hC z)⟩
    have hx := one_le_clog_succ hN₁
    have hy := clog_size_le hN₁ hS
    have hnat : ((P.headers M).debate K).fixedFields.cost ≤
        (A * 21 + 2 * (1 + Nat.clog 2 K)) * Nat.clog 2 (N + 1) ^ 2 := by
      refine ((P.headers M).cost_le K).trans ((Nat.add_le_add_right hcost _).trans ?_)
      generalize Nat.clog 2 (N + 1) = x at *
      have hxx : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      rw [add_mul, mul_assoc A]
      refine Nat.add_le_add (Nat.mul_le_mul_left A (by omega))
        (Nat.le_mul_of_pos_right _ (by omega))
    refine (Nat.cast_le.mpr hnat).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    nlinarith [clog_succ_le_logb hN₁, (Nat.cast_nonneg (Nat.clog 2 (N + 1)) : (0 : ℝ) ≤ _)]
  · obtain ⟨M, q, A, hM, hq, h⟩ := exists_threeStage hPCPP hp₀ hp₁
    generalize ⌈1 / ε⌉₊ = K at *
    refine ⟨M, (A * 21 + 2 * (1 + Nat.clog 2 K) : ℕ) * 2, NeZero.one_le, fun {N} hN => ?_⟩
    have hN₁ : 1 ≤ N := by omega
    have : NeZero N := ⟨by omega⟩
    obtain ⟨C, hC, hS⟩ := Task.audit.exists_circuit (N := N)
    obtain ⟨P, rfl, hP, hcost⟩ := h C
    refine ⟨(P.headers M).debate K, (P.headers M).judge K P.judge, ?_,
      (P.headers M).wrongPairs hN (by omega) P.judge (fun z i => P.policy M z i)
        (fun z i => hC z ▸ hP z i) fun z i p hp => (P.announced_policy M z i hp).trans (hC z)⟩
    have hx := one_le_clog_succ hN₁
    have hy := clog_size_le hN₁ hS
    have hnat : ((P.headers M).debate K).fixedFields.cost ≤
        (A * 21 + 2 * (1 + Nat.clog 2 K)) * Nat.clog 2 (N + 1) := by
      refine ((P.headers M).cost_le K).trans ((Nat.add_le_add_right hcost _).trans ?_)
      rw [add_mul, mul_assoc A]
      refine Nat.add_le_add (Nat.mul_le_mul_left A (by omega))
        (Nat.le_mul_of_pos_right _ (by omega))
    refine (Nat.cast_le.mpr hnat).trans ?_
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (clog_succ_le_logb hN₁) (Nat.cast_nonneg _)

end TrulyConcurrentDebate
