module

public import TrulyConcurrentDebate.BatchBounds
public import TrulyConcurrentDebate.OpeningLeakage
public import TrulyConcurrentDebate.Separation

/-!
# One and two batches: the lower bounds and the optimum

Theorem 8.8. The upper bounds are in `BatchBounds`. This file proves the lower bounds and puts
the two together.

* One batch needs `Ω(log² N)` bits (`Task.one_batch_lower`). "Give a sender a positive record and
  a receiver a negative one", generate the tape with public coins, and let each party simulate its
  team's witness. With one batch the questions depend on the tape alone and "the answer menus
  factor across teams", so the sender can send its answers inside one interaction, in at most
  `B + 1` bits (`Batches.toOneWay`). The receiver finds a differing coordinate with probability at
  least `1 − 2ε`, and Lemma 8.5 applies.
* Any number of batches needs `Ω(log N)` bits (`Task.batches_lower`), by the counting argument of
  Proposition 8.1 on the records of Proposition 8.6 (`Task.le_sum_of_inspects`).
* `batchCost` is the optimum, and `Task.batch_optimum` is Theorem 8.8.
-/

@[expose] public section

open Asymptotics Filter Real

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### Reading one address -/

/-- "Coupling both plays as in" Proposition 8.1 "yields a difference with probability at least
`1−2ε`", for the given witnesses. -/
theorem Protocol.Reads.le_expect_of_securesWith {P : Protocol N} {L} (hL : P.Reads L)
    {x y : Word N} {ε : ℝ} {μ : PMF (P.Plan .pos)} {ν : PMF (P.Plan .neg)}
    (hμ : P.SecuresWith x .pos true ε μ) (hν : P.SecuresWith y .neg false ε ν) :
    1 - 2 * ε ≤ expect μ fun p => expect ν fun q =>
      Pr (L (Advocate.pair .pos p q)) {r | x r.1 ≠ y r.1} := by
  classical
  have h₁ := hμ ν
  have h₂ := hν μ
  rw [outcome_neg] at h₂
  rw [Pr_outcome] at h₁ h₂
  have key (p : P.Plan .pos) (q : P.Plan .neg) :
      1 - (Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true} +
        Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) ≤
          Pr (L (Advocate.pair .pos p q)) {r | x r.1 ≠ y r.1} := by
    rw [hL, hL, Pr_map, Pr_map, sub_le_iff_le_add]
    simp only [Pr_eq_expect, ← expect_add]
    refine le_expect _ fun r => ?_
    by_cases h : x r.1 = y r.1
    · cases hv : r.2 (y r.1) <;> simp [h, hv]
    · simp only [Set.mem_ofPred_eq, ne_eq, h, not_false_eq_true, ite_true, Set.mem_preimage]
      split_ifs <;> norm_num
  calc 1 - 2 * ε ≤ 1 - ((expect μ fun p => expect ν fun q =>
          Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true}) +
        expect μ fun p => expect ν fun q =>
          Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) := by linarith
    _ = expect μ fun p => expect ν fun q =>
        1 - (Pr (P.verdict x (Advocate.pair .pos p q)) {v | v ≠ true} +
          Pr (P.verdict y (Advocate.pair .pos p q)) {v | v ≠ false}) := by
      simp only [expect_const_sub, expect_add]
    _ ≤ _ := expect_mono _ fun p => expect_mono _ fun q => key p q

namespace Batches

variable {k : ℕ} (P : Batches N k)

/-- The referee reads the address it chooses after the interaction. -/
theorem reads : P.protocol.Reads fun p =>
    P.law.map fun ω => (P.address ω (P.run ω p), P.rule ω (P.run ω p)) := by
  intro z p
  change P.law.map (P.verdict z p) = _
  rw [PMF.map_comp]
  rfl

/-! ### One batch -/

section One

variable (P : Batches N 1)

/-- The interaction assembled from a message that carries the answers of team `i` and the plan
`q` of the other team. -/
noncomputable def merge (ω : P.Tape) (i : Advocate) (m : P.Interaction) (q : P.Plan i.opp) :
    P.Interaction :=
  fun c => if P.owner c = i then m c else P.run ω (Advocate.pair i (Classical.arbitrary _) q) c

/-- "For fixed questions the answer menus factor across teams": the answers of `i` to the
questions of the tape and the plan of its opponent give the interaction. -/
theorem merge_run (ω : P.Tape) (i : Advocate) (p : P.Plan i) (q₀ q : P.Plan i.opp) :
    P.merge ω i (P.run ω (Advocate.pair i p q₀)) q = P.run ω (Advocate.pair i p q) := by
  funext c
  unfold merge
  split_ifs with h
  · rw [P.run_one, P.run_one]
    exact Sigma.ext rfl (heq_of_eq ((P.reply_pair_self p q₀ ⟨c, h⟩ _).trans
      (P.reply_pair_self p q ⟨c, h⟩ _).symm))
  · have h' : P.owner c = i.opp := Advocate.eq_opp_of_ne h
    rw [P.run_one, P.run_one]
    exact Sigma.ext rfl (heq_of_eq ((P.reply_pair_opp _ q ⟨c, h'⟩ _).trans
      (P.reply_pair_opp p q ⟨c, h'⟩ _).symm))

/-- The one-way protocol in step 1 of the proof of Theorem 8.8. The tape is the public coin. The
sender draws its team's plan from its witness for `x` and sends the interaction that it gives
against a fixed opponent. The receiver draws its team's plan from its witness for `y`, assembles
the interaction and outputs the referee's address, read through `dec`. -/
noncomputable def toOneWay (i : Advocate) {X Y : Type} (wx : X → PMF (P.Plan i))
    (wy : Y → PMF (P.Plan i.opp)) {n : ℕ} (dec : Fin N → Fin n) : OneWay X Y n where
  Coins := P.Tape
  fintypeCoins := Fintype.ofFinite _
  law := P.law
  Msg := P.Interaction
  fintypeMsg := Fintype.ofFinite _
  send ω x := (wx x).map fun p => P.run ω (Advocate.pair i p (Classical.arbitrary _))
  out ω m y := (wy y).map fun q => dec (P.address ω (P.merge ω i m q))

/-- "The sender can index its answer tuple in `B + 1` bits." -/
theorem bits_toOneWay_le (i : Advocate) {X Y : Type} (wx : X → PMF (P.Plan i))
    (wy : Y → PMF (P.Plan i.opp)) {n : ℕ} (dec : Fin N → Fin n) (E : Encoding P.Interaction) :
    (P.toOneWay i wx wy dec).bits ≤ E.cost + 1 := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
  have h : Fintype.card (P.toOneWay i wx wy dec).Msg = Nat.card P.Interaction :=
    Nat.card_eq_fintype_card.symm
  rw [h]
  exact E.card_le.trans (Nat.sub_le _ _)

/-- The receiver outputs a coordinate in `S` with probability at least `1 − 2ε`, where `S`
contains `dec j` whenever `x` and `y` differ at `j`. -/
theorem toOneWay_success {X Y : Type} (wx : X → PMF (P.Plan .pos)) (wy : Y → PMF (P.Plan .neg))
    {n : ℕ} (dec : Fin N → Fin n) {ε : ℝ} (u : X) (v : Y) {x y : Word N}
    (hx : P.protocol.SecuresWith x .pos true ε (wx u))
    (hy : P.protocol.SecuresWith y .neg false ε (wy v)) {S : Set (Fin n)}
    (hS : ∀ j, x j ≠ y j → dec j ∈ S) :
    1 - 2 * ε ≤ Pr ((P.toOneWay .pos wx wy dec).output u v) S := by
  classical
  calc 1 - 2 * ε ≤ expect (wx u) fun p => expect (wy v) fun q =>
        Pr (P.law.map fun ω => (P.address ω (P.run ω (Advocate.pair .pos p q)),
          P.rule ω (P.run ω (Advocate.pair .pos p q)))) {r | x r.1 ≠ y r.1} :=
        P.reads.le_expect_of_securesWith hx hy
    _ ≤ expect (wx u) fun p => expect (wy v) fun q => expect P.law fun ω =>
        if dec (P.address ω (P.run ω (Advocate.pair .pos p q))) ∈ S then 1 else 0 := by
      refine expect_mono _ fun p => expect_mono _ fun q => ?_
      rw [Pr_map, Pr_eq_expect]
      refine expect_mono _ fun ω => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      split_ifs with h₁ h₂ <;> first | exact absurd (hS _ h₁) h₂ | norm_num
    _ = Pr ((P.toOneWay .pos wx wy dec).output u v) S := by
      rw [OneWay.output, Pr_bind]
      simp only [Pr_bind]
      change _ = expect P.law fun ω => expect ((wx u).map fun p =>
        P.run ω (Advocate.pair .pos p (Classical.arbitrary _))) fun m =>
          Pr ((wy v).map fun q => dec (P.address ω (P.merge ω .pos m q))) S
      simp only [expect_map, Pr_map, merge_run]
      rw [expect_comm P.law (wx u)]
      refine congrArg _ (funext fun p => ?_)
      simp only [Pr_eq_expect]
      rw [expect_comm P.law (wy v)]
      rfl

end One

end Batches

/-! ### The lower bound for one batch -/

/-- `log² N ≤ 4 log² n` once `n ≥ α N` and `N > 1/α²`, since then `n² ≥ N`. -/
theorem logb_sq_le_of_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hN : 1 / α ^ 2 < N) (hN1 : 1 ≤ N)
    (hn : α * N ≤ n) : logb 2 N ^ 2 ≤ 4 * logb 2 n ^ 2 := by
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : logb 2 N / 2 ≤ logb 2 n := by
    have hsq : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN
      nlinarith [mul_le_mul hn hn (by positivity) (Nat.cast_nonneg n)]
    have := Real.logb_le_logb_of_le one_lt_two (by linarith) hsq
    rw [Real.logb_pow] at this
    push_cast at this
    linarith
  have hlogN : 0 ≤ logb 2 N := Real.logb_nonneg one_lt_two hN1'
  have : (logb 2 N / 2) ^ 2 ≤ logb 2 n ^ 2 := pow_le_pow_left₀ (by positivity) hlog 2
  nlinarith

/-- **Theorem 8.8**, the lower bound for one batch, on two adjacent layers placed in the records
by a substitution as in Proposition 8.6. "Give a sender a positive record and a receiver a negative
one", and apply Lemma 8.5 to the one-way protocol `Batches.toOneWay`. -/
theorem one_batch_lower_layers (hUR : UniversalRelationBound) {θ α ε : ℝ} (hθ : 0 < θ)
    (hα : 0 < α) (hε : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N n t : ℕ, N₀ ≤ N → α * N ≤ n → t ≤ n → θ * n ≤ t →
      θ * n ≤ (n - t : ℕ) → ∀ (σ : Substitution n N) (P : Batches N 1)
        (E : Encoding P.Interaction) (w : ∀ i, layerRecords σ t i → PMF (P.Plan i)),
        (∀ i (z : layerRecords σ t i), P.protocol.SecuresWith z.val i i.answer ε (w i z)) →
          c * logb 2 N ^ 2 ≤ E.cost + 1 := by
  obtain ⟨K₈, hK₈, n₀, hlayer⟩ := layer_lower_bound hUR hθ (c := 1 - 2 * ε) (by linarith)
  refine ⟨K₈ / 4, by positivity, max (⌈n₀ / α⌉₊ + 1) (⌈1 / α ^ 2⌉₊ + 1), ?_⟩
  intro N n t hN hn htn hθt hθnt σ P E w hw
  have hN₁ : (n₀ : ℝ) / α < N := by
    have := Nat.le_ceil ((n₀ : ℝ) / α)
    have : ((⌈(n₀ : ℝ) / α⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_max_le_left hN
    push_cast at this
    linarith
  have hN₂ : 1 / α ^ 2 < N := by
    have := Nat.le_ceil (1 / α ^ 2)
    have : ((⌈1 / α ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
    push_cast at this
    linarith
  have hαN : (n₀ : ℝ) < α * N := by
    rw [div_lt_iff₀ hα] at hN₁
    linarith
  have hn₀ : n₀ ≤ n := by exact_mod_cast (hαN.trans_le hn).le
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := (lt_of_le_of_lt (Nat.cast_nonneg _) hαN).trans_le hn
    exact_mod_cast this
  have : NeZero n := ⟨by omega⟩
  have hN1 : 1 ≤ N := le_trans (by omega) (le_of_max_le_left hN)
  let wx := w .pos ∘ toRecord σ .pos (s := t) (by simp)
  let wy := w .neg ∘ toRecord σ .neg (s := t - 1) (by simp)
  let dec : Fin N → Fin n := fun j => (σ.inspection (j, id)).1
  have hdec {x y : Word n} {s s' : ℕ} (hx : weight x = s) (hy : weight y = s') (j : Fin N)
      (h : σ.apply x j ≠ σ.apply y j) :
      dec j ∈ {k | (⟨x, hx⟩ : Layer n s).val k ≠ (⟨y, hy⟩ : Layer n s').val k} :=
    σ.ne_of_apply_ne h
  have hsucc : ∀ u v, 1 - 2 * ε ≤
      Pr ((P.toOneWay .pos wx wy dec).output u v) {j | u.val j ≠ v.val j} := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact P.toOneWay_success wx wy dec ⟨x, hx⟩ ⟨y, hy⟩ (hw .pos _) (hw .neg _) (hdec hx hy)
  have hbits := (hlayer n t hn₀ htn hθt hθnt).1 _ hsucc
  have hB : ((P.toOneWay .pos wx wy dec).bits : ℝ) ≤ E.cost + 1 := by
    exact_mod_cast P.bits_toOneWay_le .pos wx wy dec E
  have hlog := logb_sq_le_of_le hα hN₂ hN1 hn
  nlinarith

/-- **Theorem 8.8**, the lower bound for one batch. On each of the three tasks a protocol with one
batch of private questions that gives the directional guarantee at a fixed `ε < 1/2` uses
`Ω(log² N)` bits, for any encoding of its interactions. -/
theorem Task.one_batch_lower (hUR : UniversalRelationBound) {T : Task} (hT : T.Interior) {ε : ℝ}
    (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (P : Batches N 1)
      (E : Encoding P.Interaction), P.protocol.Directional (T.problem N) ε →
        c * logb 2 N ^ 2 ≤ E.cost + 1 := by
  obtain ⟨θ, α, hθ, hα, N₁, hN₁3, hN₁⟩ := Task.exists_layer_params hT
  obtain ⟨c, hc, N₀, h⟩ := one_batch_lower_layers hUR hθ hα hε
  refine ⟨c, hc, max N₀ N₁, fun N hN P E hdir => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN₁ N (le_of_max_le_right hN)
  obtain ⟨w, hw⟩ := Task.exists_witnesses hT (hN₁3.trans (le_of_max_le_right hN)) hdir
  exact h N (T.layerDim N) (T.layerTop N) (le_of_max_le_left hN) h₁ h₂ h₃ h₄ (T.layerSub N) P E
    w hw

/-! ### The lower bound for any number of batches -/

namespace Task

/-- The two layers lie inside the cube, and the cube has at least `N/9` coordinates. -/
theorem layer_sizes {T : Task} (hT : T.Interior) (hN : 3 ≤ N) :
    1 ≤ T.layerTop N ∧ T.layerTop N ≤ T.layerDim N ∧ N ≤ 9 * T.layerDim N := by
  cases T with
  | parity =>
    simp only [layerTop, layerDim]
    omega
  | threshold θ =>
    obtain ⟨h₀, h₁⟩ := hT
    simp only [layerTop, layerDim]
    refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, Nat.ceil_le.mpr ?_, by omega⟩
    · rw [Ne, Nat.ceil_eq_zero, not_le]
      exact mul_pos h₀ (by exact_mod_cast (show 0 < N by omega))
    · have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
  | audit =>
    have hm := auditSize_pos hN
    simp only [layerTop, layerDim]
    refine ⟨hm, by omega, ?_⟩
    rw [auditSize]
    omega

/-- "The counting argument of" Proposition 8.1 on the records `𝒵_±`. For each coordinate `k` of
the cube take two records whose preimages differ at `k` alone. Some address that the substitution
reads at `k` is inspected with probability at least `1 − 2ε`, and summing over `k` gives
`(1 − 2ε) n ≤ ∑ K` with `n ≥ N/9`. -/
theorem le_sum_of_inspects {T : Task} (hT : T.Interior) (hN : 3 ≤ N) {P : Protocol N}
    {K : Fin N → ℝ} (hK : P.Inspects K) {ε : ℝ} (h : P.Directional (T.problem N) ε) :
    (1 - 2 * ε) * (N / 9) ≤ ∑ j, K j := by
  classical
  obtain ⟨ht1, htn, hn9⟩ := layer_sizes hT hN
  have : NeZero (T.layerDim N) := ⟨by omega⟩
  have hK0 := hK.nonneg
  by_cases hε : 1 - 2 * ε < 0
  · have : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK0 j
    have : (1 - 2 * ε) * (N / 9 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε.le (by positivity)
    linarith
  rw [not_lt] at hε
  have key (k : Fin (T.layerDim N)) :
      1 - 2 * ε ≤ ∑ j with ((T.layerSub N).inspection (j, id)).1 = k, K j := by
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq
      (show T.layerTop N - 1 ≤ (Finset.univ.erase k).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
    have hk : k ∉ A := fun hk => by simpa using hA hk
    have hwy : weight (ofFinset A) = T.layerTop N - 1 := by rw [weight_ofFinset, hcard]
    have hwx : weight (ofFinset (insert k A)) = T.layerTop N := by
      rw [weight_ofFinset, Finset.card_insert_of_notMem hk, hcard]
      omega
    have hzx : (T.layerSub N).apply (ofFinset (insert k A)) ∈ T.records N .pos := by
      change _ ∈ (T.layerSub N).apply '' {x | weight x = T.layerTop N}
      exact Set.mem_image_of_mem _ hwx
    have hzy : (T.layerSub N).apply (ofFinset A) ∈ T.records N .neg := by
      change _ ∈ (T.layerSub N).apply '' {x | weight x = T.layerTop N - 1}
      exact Set.mem_image_of_mem _ hwy
    obtain ⟨hpx, hdx⟩ := records_spec hT hN .pos hzx
    obtain ⟨hpy, hdy⟩ := records_spec hT hN .neg hzy
    refine (hK.one_sub_le_sum ((h ⟨_, hpx⟩).1 hdx) ((h ⟨_, hpy⟩).2 hdy)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hK0 j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := (T.layerSub N).ne_of_apply_ne hj
    by_contra hne
    exact this (by simp [ofFinset, hne])
  calc (1 - 2 * ε) * (N / 9) ≤ (1 - 2 * ε) * T.layerDim N := by
        refine mul_le_mul_of_nonneg_left ?_ hε
        have : (N : ℝ) ≤ 9 * T.layerDim N := by exact_mod_cast hn9
        linarith
    _ = ∑ _k : Fin (T.layerDim N), (1 - 2 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k, ∑ j with ((T.layerSub N).inspection (j, id)).1 = k, K j :=
        Finset.sum_le_sum fun k _ => key k
    _ = ∑ j, K j := Finset.sum_fiberwise _ _ _

/-- **Theorem 8.8**, the lower bound for any number of batches. "For each fixed tape it gives fewer
than `2^{B+1}` possible addresses. The counting argument of" Proposition 8.1 "gives
`Ω(log N)`." -/
theorem batches_lower {T : Task} (hT : T.Interior) (hN : 3 ≤ N) {k : ℕ} (P : Batches N k)
    (E : Encoding P.Interaction) {ε : ℝ} (h : P.protocol.Directional (T.problem N) ε) :
    (1 - 2 * ε) * (N / 9) ≤ 2 ^ (E.cost + 1) - 1 :=
  (le_sum_of_inspects hT hN P.inspects h).trans (P.sum_addressWeight_le E)

end Task

/-! ### The optimum -/

/-- The optimal communication with `k` batches of private referee questions: the least cost of an
encoding of the interactions of a protocol with `k` batches that attains (2.2) for `f` at error
`ε`. It is `⊤` if no protocol does. -/
noncomputable def batchCost (k : ℕ) (ε : ℝ) (f : Problem N) : ℕ∞ :=
  ⨅ (P : Batches N k) (_ : P.protocol.Correct f ε) (E : Encoding P.Interaction), (E.cost : ℕ∞)

theorem batchCost_le {k : ℕ} {ε : ℝ} {f : Problem N} {P : Batches N k}
    (hP : P.protocol.Correct f ε) (E : Encoding P.Interaction) : batchCost k ε f ≤ E.cost :=
  iInf_le_of_le P <| iInf_le_of_le hP <| iInf_le _ E

/-- A property of costs that holds for every admissible protocol and is closed upwards holds for
the optimum. -/
theorem batchCost_spec {k : ℕ} {ε : ℝ} {f : Problem N} {Q : ℕ → Prop}
    (hQ : ∀ a b, a ≤ b → Q a → Q b)
    (h : ∀ P : Batches N k, P.protocol.Correct f ε → ∀ E : Encoding P.Interaction, Q E.cost)
    (hfin : batchCost k ε f ≠ ⊤) : Q (batchCost k ε f).toNat := by
  by_contra hB
  set B := (batchCost k ε f).toNat
  have hB' : batchCost k ε f = B := (ENat.natCast_toNat hfin).symm
  have : ((B + 1 : ℕ) : ℕ∞) ≤ batchCost k ε f := by
    refine le_iInf fun P => le_iInf fun hP => le_iInf fun E => ?_
    by_contra hlt
    have hle : E.cost ≤ B := by
      have : (E.cost : ℕ∞) < (B + 1 : ℕ) := not_le.mp hlt
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    exact hB (hQ _ _ hle (h P hP E))
  rw [hB', Nat.cast_le] at this
  omega

/-- Bounds of order `log²` on both sides give `Θ(log²(N+1))`. -/
theorem isTheta_logb_succ_sq {u : ℕ → ℕ} {c K : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hu : ∀ N : ℕ, 3 ≤ N → (u N : ℝ) ≤ K * logb 2 (N + 1) ^ 2)
    (hl : ∀ N ≥ N₀, c * logb 2 N ^ 2 ≤ u N + 1) :
    (fun N => (u N : ℝ)) =Θ[atTop] fun N : ℕ => logb 2 ((N : ℝ) + 1) ^ 2 := by
  have hlog : Tendsto (fun N : ℕ => logb 2 (N : ℝ)) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  constructor
  · refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (sq_nonneg _)]
    exact hu N hN
  · refine IsBigO.of_bound (8 / c) ?_
    filter_upwards [hlog.eventually_ge_atTop (Real.sqrt (2 / c)), eventually_ge_atTop N₀,
      eventually_ge_atTop 2] with N h hN hN2
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hl' := hl N hN
    -- `log(N+1) ≤ 2 log N`, since `N + 1 ≤ N²`.
    have h₁ : logb 2 ((N : ℝ) + 1) ≤ 2 * logb 2 N := by
      have := Real.logb_le_logb_of_le one_lt_two (by positivity)
        (show (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 by nlinarith)
      rw [Real.logb_pow] at this
      push_cast at this
      exact this
    have h₀ : 0 ≤ logb 2 ((N : ℝ) + 1) := Real.logb_nonneg one_lt_two (by linarith)
    have hsq : 2 / c ≤ logb 2 N ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity)] at this
    -- `u N ≥ 1`, since `c log² N ≥ 2`.
    have hu1 : (1 : ℝ) ≤ u N := by
      have : 2 ≤ c * logb 2 N ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    rw [norm_of_nonneg (sq_nonneg _), norm_of_nonneg (Nat.cast_nonneg _)]
    have h₂ : logb 2 ((N : ℝ) + 1) ^ 2 ≤ 4 * logb 2 N ^ 2 := by
      have := pow_le_pow_left₀ h₀ h₁ 2
      linarith
    have h₃ : c * logb 2 N ^ 2 ≤ 2 * u N := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith

/-- **Theorem 8.8** (one and two batches). "For fixed `0<ε<1/2`, on each of the three tasks the
optimum communication with private referee questions is `Θ(log² N)` for one batch and `Θ(log N)`
for two. The upper bounds apply to polynomial-size circuit families."

The optimum is `batchCost`. The upper bounds for circuits are `one_batch` and `two_batches`. The
lower bound for one batch uses the universal-relation bound `hUR` through Lemma 8.5, and the upper
bounds use the PCPP hypothesis `hPCPP`. -/
theorem Task.batch_optimum (hUR : UniversalRelationBound) (hPCPP : StrongCanonicalPCPP)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {T : Task} (hT : T.Interior) :
    ((fun N : ℕ => ((batchCost 1 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 ((N : ℝ) + 1) ^ 2) ∧
    ((fun N : ℕ => ((batchCost 2 ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
      fun N : ℕ => logb 2 ((N : ℝ) + 1)) := by
  obtain ⟨_, K₁, h1⟩ := one_batch hPCPP h₀ h₁
  obtain ⟨_, K₂, h2⟩ := two_batches hPCPP h₀ h₁
  -- The circuits of the tasks have size polynomial in `N`.
  have hsize (N : ℕ) (hN : 1 ≤ N) : ∃ C : Circuit N, C.Decides (T.problem N) ∧
      logb 2 ((N : ℝ) + C.size + 2) ≤ 32 * logb 2 (N + 1) := by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨C, hC, hS⟩ := T.exists_circuit (N := N)
    exact ⟨C, hC, logb_size_le hN hS⟩
  have hup1 (N : ℕ) (hN : 3 ≤ N) : ∃ B : ℕ, (B : ℝ) ≤ |K₁| * 33 * logb 2 (N + 1) ^ 2 ∧
      batchCost 1 ε (T.problem N) ≤ B := by
    obtain ⟨C, hC, hS⟩ := hsize N (by omega)
    obtain ⟨P, -, hP, hcost⟩ := h1 (by omega : 1 ≤ N) _ C hC
    refine ⟨_, hcost.trans ?_, batchCost_le hP _⟩
    have h₂ := one_le_logb_succ (show 1 ≤ N by omega)
    have h₃ : logb 2 ((C.size : ℝ) + 2) ≤ 32 * logb 2 (N + 1) :=
      (logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).trans hS
    have h₄ : 0 ≤ logb 2 ((C.size : ℝ) + 2) :=
      logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size)])
    calc K₁ * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2))
        ≤ |K₁| * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
      _ ≤ |K₁| * (logb 2 (N + 1) ^ 2 + 32 * logb 2 (N + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K₁)
          nlinarith
      _ = |K₁| * 33 * logb 2 (N + 1) ^ 2 := by ring
  have hup2 (N : ℕ) (hN : 3 ≤ N) : ∃ B : ℕ, (B : ℝ) ≤ |K₂| * 32 * logb 2 (N + 1) ∧
      batchCost 2 ε (T.problem N) ≤ B := by
    obtain ⟨C, hC, hS⟩ := hsize N (by omega)
    obtain ⟨P, -, hP, hcost⟩ := h2 (by omega : 1 ≤ N) _ C hC
    refine ⟨_, hcost.trans ?_, batchCost_le hP _⟩
    have h₄ : 0 ≤ logb 2 ((N : ℝ) + C.size + 2) := logb_nonneg one_lt_two (by
      linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    calc K₂ * logb 2 (N + C.size + 2) ≤ |K₂| * logb 2 (N + C.size + 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self K₂) h₄
      _ ≤ |K₂| * (32 * logb 2 (N + 1)) := mul_le_mul_of_nonneg_left hS (abs_nonneg K₂)
      _ = |K₂| * 32 * logb 2 (N + 1) := by ring
  have hfin {k : ℕ} {X : ℝ} (N : ℕ)
      (h : ∃ B : ℕ, (B : ℝ) ≤ X ∧ batchCost k ε (T.problem N) ≤ B) :
      batchCost k ε (T.problem N) ≠ ⊤ ∧ ((batchCost k ε (T.problem N)).toNat : ℝ) ≤ X := by
    obtain ⟨B, hBK, hB⟩ := h
    exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top B) hB,
      (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hB)).trans hBK⟩
  constructor
  · obtain ⟨c, hc, N₀, hlow⟩ := Task.one_batch_lower hUR hT h₁
    refine isTheta_logb_succ_sq hc (N₀ := max N₀ 3)
      (fun N hN => (hfin N (hup1 N hN)).2) fun N hN => ?_
    have hN3 : 3 ≤ N := le_of_max_le_right hN
    exact batchCost_spec (Q := fun B => c * logb 2 N ^ 2 ≤ B + 1)
      (fun a b hab h => h.trans (by gcongr))
      (fun P hP E => hlow N (le_of_max_le_left hN) P E hP.directional) (hfin N (hup1 N hN3)).1
  · refine isTheta_logb_succ h₁ (fun N hN => (hfin N (hup2 N hN)).2) fun N hN => ?_
    exact batchCost_spec (Q := fun B => (1 - 2 * ε) * (N / 9) ≤ 2 ^ (B + 1) - 1)
      (fun a b hab h => h.trans (sub_le_sub_right (pow_le_pow_right₀ one_le_two
        (Nat.succ_le_succ hab)) 1))
      (fun P hP E => Task.batches_lower hT hN P E hP.directional) (hfin N (hup2 N hN)).1

end TrulyConcurrentDebate
