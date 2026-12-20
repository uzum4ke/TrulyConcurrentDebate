module

public import TrulyConcurrentDebate.Separation

/-!
# Changing disclosure alone

Theorem 8.2 at bounded error. One order of height two carries two disclosure rules. Under the local
rule each reply sees its own opening, and under the public rule it sees the whole first layer. The
zero-error part is in `ExactExchange`.

The same comparison on the order of Construction 7.1, stated after Theorem 8.2 in the paper, is
`changing_disclosure_three_stages`.
-/

@[expose] public section

open Asymptotics Filter Real

namespace TrulyConcurrentDebate

open Debate

variable {N : ℕ}

/-! ### The public rule on a round order -/

/-- Full disclosure on a round order of height `r` costs as much as `r` public rounds. The bound
allows a random judge and needs only the directional guarantee. -/
theorem Task.rpow_le_cost_full (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior)
    {O : LabelledOrder} (hround : ∀ d e : O, O.rank d < O.rank e → d < e) (hO : 1 ≤ O.height)
    {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (M : O → Type) [∀ e, Finite (M e)] [∀ e, Nonempty (M e)]
        (J : RandomJudge ((Disclosure.full O).debate M).Transcript N)
        (E : Encoding ((Disclosure.full O).debate M).Transcript),
          (((Disclosure.full O).debate M).protocol J).Directional (T.problem N) ε →
            c * (N : ℝ) ^ (1 / roundExponent O.height : ℝ) ≤ E.cost := by
  obtain ⟨c, hc, N₀, h⟩ := T.rpow_le_cost hs hT hO h₀ hε
  refine ⟨c, hc, N₀, fun N hN M _ _ J E hJ => ?_⟩
  obtain ⟨D, J', E', hJ', hE⟩ := Disclosure.exists_public_of_full hround J E hJ
  exact (h N hN D J' E' hJ').trans (Nat.cast_le.mpr hE)

/-- The same bound for the optimal cost under the rule. -/
theorem Task.rpow_le_optimal_full (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior)
    {O : LabelledOrder} (hround : ∀ d e : O, O.rank d < O.rank e → d < e) (hO : 1 ≤ O.height)
    {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((⌈c * (N : ℝ) ^ (1 / roundExponent O.height : ℝ)⌉₊ : ℕ) : ℕ∞) ≤
        (Disclosure.full O).cost ε (T.problem N) := by
  obtain ⟨c, hc, N₀, h⟩ := T.rpow_le_cost_full hs hT hround hO h₀ hε
  exact ⟨c, hc, N₀, fun N hN => Disclosure.le_cost_iff.mpr fun M _ _ J hJ E =>
    Nat.cast_le.mpr (Nat.ceil_le.mpr (h N hN M J.toRandom E hJ.directional))⟩

/-! ### The order and its two rules -/

/-- The order of Theorem 8.2. "Take all `6T` openings and the two headers of Theorem 6.4 in one
layer and the `6T` replies in a second. Require every opening and header to precede every
reply." -/
def matchedOrder (M : ℕ) : LabelledOrder :=
  (twoStageOrder M).wait (.earlierRanks (twoStageOrder M))

/-- The rule `q^Loc`, which delivers "one designated opening to each reply". -/
def localRule (M : ℕ) : Disclosure (matchedOrder M) :=
  Disclosure.ofWaits (.earlierRanks (twoStageOrder M))

/-- The rule `q^Pub`, which delivers "the whole first layer". -/
def publicRule (M : ℕ) : Disclosure (matchedOrder M) := Disclosure.full (matchedOrder M)

open TwoStageEvent in
/-- In the first layer are the headers and the openings. -/
theorem matchedOrder_lt_iff {M : ℕ} {d e : matchedOrder M} :
    d < e ↔ (∀ i t k, d ≠ answer i t k) ∧ ∃ i t k, e = answer i t k := by
  have h (d e : twoStageOrder M) : (twoStageOrder M).rank d < (twoStageOrder M).rank e ↔
      (∀ i t k, d ≠ answer i t k) ∧ ∃ i t k, e = answer i t k := by
    rw [rank_twoStageOrder, rank_twoStageOrder]
    cases e with
    | header i => exact iff_of_false (by cases d <;> simp) (by rintro ⟨-, _, _, _, h⟩; cases h)
    | ask i t k => exact iff_of_false (by cases d <;> simp) (by rintro ⟨-, _, _, _, h⟩; cases h)
    | answer i t k =>
      cases d with
      | header j => exact iff_of_true one_lt_two ⟨fun _ _ _ h => (by cases h), i, t, k, rfl⟩
      | ask j s l => exact iff_of_true one_lt_two ⟨fun _ _ _ h => (by cases h), i, t, k, rfl⟩
      | answer j s l => exact iff_of_false (lt_irrefl _) fun h => h.1 j s l rfl
  exact h d e

open TwoStageEvent in
/-- The local rule delivers exactly the designated opening. -/
theorem mem_localRule_iff {M : ℕ} {i : Advocate} {t : Trial M} {k : Question}
    {d : (matchedOrder M).past (answer i t k)} :
    d ∈ localRule M (answer i t k) ↔ d.val = ask i.opp t k := lt_answer

open TwoStageEvent in
/-- The public rule delivers every header and every opening. -/
theorem mem_publicRule {M : ℕ} {e : matchedOrder M} (d : (matchedOrder M).past e) :
    d ∈ publicRule M e := trivial

theorem height_matchedOrder {M : ℕ} (hM : 1 ≤ M) : (matchedOrder M).height = 2 :=
  LabelledOrder.height_wait_earlierRanks.trans (height_twoStageOrder hM)

theorem matchedOrder_round {M : ℕ} (d e : matchedOrder M)
    (h : (matchedOrder M).rank d < (matchedOrder M).rank e) : d < e := by
  have hr (e : matchedOrder M) : (matchedOrder M).rank e = (twoStageOrder M).rank e :=
    LabelledOrder.rank_wait_earlierRanks (O := twoStageOrder M) e
  rw [hr, hr] at h
  exact h

/-! ### Theorem 8.2 at bounded error -/

/-- **Theorem 8.2**, the local rule. "Proposition 2.5 preserves the distribution of the entire
transcript, so the two-stage bound still holds." -/
theorem localRule_cost_le (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
      (localRule M).cost ε (T.problem N) ≤ (⌊K * logb 2 (N + 1) ^ 2⌋₊ : ℕ) := by
  obtain ⟨M, K, hM, h⟩ := Task.two_stages hPCPP h₀ h₁
  refine ⟨M, K, hM, fun N hN T => ?_⟩
  obtain ⟨R, hR, hR', J, hJ, hcost⟩ := h hN T
  have hJ' : ((@Disclosure.debate (matchedOrder M) (localRule M) R hR hR').protocol
      J.toRandom).Correct (T.problem N) ε := fun z i =>
    Disclosure.secures_ofWaits (.earlierRanks (twoStageOrder M)) R J.toRandom (hJ z i)
  exact (Disclosure.cost_le (O := matchedOrder M) (hf := hR) (hn := hR') hJ'
    (fullDisclosure (twoStageOrder M) R).fixedFields).trans (Nat.cast_le.mpr (Nat.le_floor hcost))

/-- **Theorem 8.2** (changing disclosure alone), bounded error. "For fixed `0 < ε < 1/2` there is a
single finite, owner-labelled order of height two, independent of `N`, with two disclosure rules
`q^Loc` and `q^Pub`. For parity and for every fixed interior cutoff, the optimal costs on this order
satisfy `B^Loc_ε(N) = O_ε(log²(N+1))`, `B^Pub_ε(N) = Ω(N^{1/5})`." The same order serves all tasks.
"The bounded-error separation transfers to audits by Theorem 2.6", so audits are included. -/
theorem changing_disclosure (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP) {ε : ℝ}
    (h₀ : 0 < ε) (h₁ : ε < 1 / 2) : ∃ M : ℕ, 1 ≤ M ∧ (matchedOrder M).height = 2 ∧
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ T : Task,
        (localRule M).cost ε (T.problem N) ≤ (⌊K * logb 2 (N + 1) ^ 2⌋₊ : ℕ)) ∧
      ∀ T : Task, T.Interior → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ((⌈c * (N : ℝ) ^ (1 / 5 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ (publicRule M).cost ε (T.problem N) := by
  obtain ⟨M, K, hM, h⟩ := localRule_cost_le hPCPP h₀ h₁
  refine ⟨M, hM, height_matchedOrder hM, ⟨K, h⟩, fun T hT => ?_⟩
  have := T.rpow_le_optimal_full hs hT (O := matchedOrder M) matchedOrder_round
    (by rw [height_matchedOrder hM]; norm_num) h₀.le h₁
  rw [height_matchedOrder hM] at this
  exact_mod_cast this

/-- "On the order of Construction 7.1 the same comparison gives `Θ_ε(log N)` with its prescribed
queries versus `Ω(N^{1/9})` under disclosure of all earlier stages". -/
theorem changing_disclosure_three_stages (hs : SwitchingLemma 16) (hPCPP : StrongCanonicalPCPP)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M : ℕ, 1 ≤ M ∧ (threeStageOrder M).height = 3 ∧ ∀ T : Task, T.Interior →
      ((fun N : ℕ => ((orderCost (threeStageOrder M) ε (T.problem N)).toNat : ℝ)) =Θ[atTop]
        fun N : ℕ => logb 2 ((N : ℝ) + 1)) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ((⌈c * (N : ℝ) ^ (1 / 9 : ℝ)⌉₊ : ℕ) : ℕ∞) ≤
        (Disclosure.full (threeStageOrder M)).cost ε (T.problem N) := by
  obtain ⟨M, hM, hheight, h⟩ := Task.three_stage_optimum hPCPP h₀ h₁
  refine ⟨M, hM, hheight, fun T hT => ⟨(h T hT).2, ?_⟩⟩
  have := T.rpow_le_optimal_full hs hT (O := threeStageOrder M)
    (fun d e hde => by rwa [rank_threeStageOrder, rank_threeStageOrder] at hde)
    (by rw [hheight]; norm_num) h₀.le h₁
  rw [hheight] at this
  exact_mod_cast this

end TrulyConcurrentDebate
