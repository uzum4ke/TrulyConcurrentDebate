module

public import TrulyConcurrentDebate.Inspection
public import TrulyConcurrentDebate.Tasks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs

/-!
# The set of inspectable addresses

Proposition 8.1. A debate that gives the directional guarantee can read enough different addresses
to settle every record, and each transcript leads to at most one of them.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N : ℕ}

namespace Protocol

variable {P : Protocol N} {K : Fin N → ℝ} {ε : ℝ}

/-- "For each relevant coordinate take a pair differing there alone and sum." -/
theorem Inspects.relevant_le (hK : P.Inspects K) {g : Word N → Bool}
    (h : P.Directional (.total g) ε) :
    (1 - 2 * ε) * {j | Relevant g j}.ncard ≤ ∑ j, K j := by
  classical
  have key (j : Fin N) (hj : Relevant g j) : 1 - 2 * ε ≤ K j := by
    obtain ⟨x, y, hxy, hg⟩ := hj
    wlog hx : g x = true generalizing x y
    · refine this y x (fun i hi => (hxy i hi).symm) hg.symm ?_
      rw [Bool.not_eq_true] at hx
      rw [hx] at hg
      exact Bool.eq_true_of_not_eq_false hg.symm
    have hy : g y = false := by
      rw [hx] at hg
      exact Bool.eq_false_of_not_eq_true hg.symm
    refine (hK.one_sub_le_sum ((h ⟨x, trivial⟩).1 hx) ((h ⟨y, trivial⟩).2 hy)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {j}) (fun i hi => ?_)
      fun i _ _ => hK.nonneg i).trans_eq (Finset.sum_singleton _ _)
    rw [Finset.mem_singleton]
    by_contra hij
    exact (Finset.mem_filter.mp hi).2 (hxy i hij)
  rw [Set.ncard_eq_toFinset_card', mul_comm, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => key j (by simpa using hj)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hK.nonneg i

/-- "Every `g`-set occurs as `D(x, y)` by placing `a` ones outside it and changing its zeros to
ones." -/
theorem Inspects.one_sub_le_sum_of_card (hK : P.Inspects K) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : P.Directional (gapThreshold N a b) ε) (s : Finset (Fin N)) (hs : s.card = b - a) :
    1 - 2 * ε ≤ ∑ j ∈ s, K j := by
  classical
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq
    (show a ≤ sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have hdisj : Disjoint t s := (Finset.subset_compl_iff_disjoint_right).mp hts
  have hwy : weight (ofFinset t) = a := by rw [weight_ofFinset, ht]
  have hwx : weight (ofFinset (t ∪ s)) = b := by
    rw [weight_ofFinset, Finset.card_union_of_disjoint hdisj]
    omega
  have hx := (h ⟨ofFinset (t ∪ s), .inr hwx.ge⟩).1 (decide_eq_true hwx.ge)
  have hy := (h ⟨ofFinset t, .inl hwy.le⟩).2 (decide_eq_false (by rw [hwy]; omega))
  refine (hK.one_sub_le_sum hx hy).trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)
  ext j
  have : j ∈ s → j ∉ t := fun hj hj' => Finset.disjoint_left.mp hdisj hj' hj
  by_cases hj : j ∈ s <;> by_cases hj' : j ∈ t <;> simp_all [ofFinset]

/-- The randomised case of (8.1). The paper averages over a uniform `g`-set. Here the average is
over the `N` cyclic intervals of length `g`, which also cover every address equally often. -/
theorem Inspects.gapThreshold_le (hK : P.Inspects K) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : P.Directional (gapThreshold N a b) ε) :
    (1 - 2 * ε) * N / (b - a : ℕ) ≤ ∑ j, K j := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hg : 0 < b - a := by omega
  rw [div_le_iff₀ (by exact_mod_cast hg)]
  have hinj (i : Fin N) : Set.InjOn (fun k : ℕ => i + Fin.ofNat N k) (Finset.range (b - a)) := by
    intro k hk l hl hkl
    have hk' : k < N := (Finset.mem_range.mp hk).trans_le (by omega)
    have hl' : l < N := (Finset.mem_range.mp hl).trans_le (by omega)
    have := congrArg Fin.val (add_left_cancel hkl)
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hl'] using this
  have hwindow (i : Fin N) : 1 - 2 * ε ≤ ∑ k ∈ Finset.range (b - a), K (i + Fin.ofNat N k) := by
    rw [← Finset.sum_image (f := K) (hinj i)]
    refine hK.one_sub_le_sum_of_card hab hb h _ ?_
    rw [Finset.card_image_of_injOn (hinj i), Finset.card_range]
  calc (1 - 2 * ε) * N = ∑ _i : Fin N, (1 - 2 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i : Fin N, ∑ k ∈ Finset.range (b - a), K (i + Fin.ofNat N k) :=
        Finset.sum_le_sum fun i _ => hwindow i
    _ = ∑ k ∈ Finset.range (b - a), ∑ j, K j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Equiv.sum_comp (Equiv.addRight (Fin.ofNat N k)) K
    _ = (∑ j, K j) * (b - a : ℕ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- "A deterministic `U` must therefore miss fewer than `g` addresses." -/
theorem Inspects.sub_add_one_le_card (hK : P.Inspects K) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (hε : ε < 1 / 2) (h : P.Directional (gapThreshold N a b) ε) (U : Finset (Fin N))
    (hU : ∀ j ∉ U, K j = 0) : N - (b - a) + 1 ≤ U.card := by
  classical
  by_contra hlt
  obtain ⟨s, hsU, hs⟩ := Finset.exists_subset_card_eq
    (show b - a ≤ Uᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have := hK.one_sub_le_sum_of_card hab hb h s hs
  rw [Finset.sum_eq_zero fun j hj => hU j (Finset.mem_compl.mp (hsU hj))] at this
  linarith

end Protocol

/-! ### Proposition 8.1 -/

section Statement

variable {Ω : Type} [Finite Ω] (law : PMF Ω) {O : Ω → LabelledOrder} (D : ∀ ω, Debate (O ω))
  (J : ∀ ω, RandomJudge (D ω).Transcript N) {B : ℕ} {ε : ℝ}

/-- The expected number of addresses inspectable at the tapes is at most `2^(B+1) − 1`. -/
theorem sum_expect_addressWeight_le (E : ∀ ω, Encoding (D ω).Transcript)
    (hB : ∀ ω, (E ω).cost ≤ B) :
    ∑ j, expect law (fun ω => (D ω).addressWeight (J ω) j) ≤ 2 ^ (B + 1) - 1 := by
  rw [← expect_finset_sum]
  refine expect_le _ fun ω => ((D ω).sum_addressWeight_le (J ω) (E ω)).trans ?_
  exact sub_le_sub_right (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (hB ω))) 1

/-- **Proposition 8.1** for a total function. Allow a free initial public draw `ω`, on which the
debate may depend, and a private random tape for the judge. If the directional guarantee holds
then `2^(B+1) − 1 ≥ (1 − 2ε) d`, where `d` is the number of relevant coordinates. -/
theorem relevant_le_of_directional (E : ∀ ω, Encoding (D ω).Transcript)
    (hB : ∀ ω, (E ω).cost ≤ B) (g : Word N → Bool)
    (h : (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Directional (.total g) ε) :
    (1 - 2 * ε) * {j | Relevant g j}.ncard ≤ 2 ^ (B + 1) - 1 :=
  ((Protocol.Inspects.initialDraw law fun ω => (D ω).inspects (J ω)).relevant_le h).trans
    (sum_expect_addressWeight_le law D J E hB)

/-- **Proposition 8.1**, equation (8.1), second case. For `F_{a,b}` with `g = b − a` and the
additional randomness, `2^(B+1) − 1 ≥ (1 − 2ε) N / g`. -/
theorem gapThreshold_le_of_directional (E : ∀ ω, Encoding (D ω).Transcript)
    (hB : ∀ ω, (E ω).cost ≤ B) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : (Protocol.initialDraw law fun ω => (D ω).protocol (J ω)).Directional
      (gapThreshold N a b) ε) :
    (1 - 2 * ε) * N / (b - a : ℕ) ≤ 2 ^ (B + 1) - 1 :=
  ((Protocol.Inspects.initialDraw law fun ω => (D ω).inspects (J ω)).gapThreshold_le hab hb h).trans
    (sum_expect_addressWeight_le law D J E hB)

/-- **Proposition 8.1**, equation (8.1), first case. For `F_{a,b}` with `g = b − a`, fixed wiring,
no public draws and a deterministic judge, `2^(B+1) − 1 ≥ N − g + 1`. -/
theorem Debate.gapThreshold_le {O : LabelledOrder} (D : Debate O) (J : Judge D.Transcript N)
    (E : Encoding D.Transcript) (hε : ε < 1 / 2) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : (D.protocol J.toRandom).Directional (gapThreshold N a b) ε) :
    N - (b - a) + 1 ≤ 2 ^ (E.cost + 1) - 1 := by
  classical
  let := Fintype.ofFinite D.Transcript
  refine ((D.inspects J.toRandom).sub_add_one_le_card hab hb hε h
    (Finset.univ.image J.address) fun j hj => ?_).trans ?_
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [Judge.toRandom, Pr_pure]
    exact ite_eq_right fun hm => hj (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
  · refine (Finset.card_image_le.trans_eq ?_).trans E.card_le
    rw [Finset.card_univ, Nat.card_eq_fintype_card]

end Statement

namespace PublicDebate

variable {r : ℕ} (D : PublicDebate r) (J : RandomJudge D.Path N) {ε : ℝ}

/-- **Proposition 8.1** for public debates, with lotteries between rounds as in the proof of
Proposition 8.4. "With the tape fixed, the paid transcript determines the reached history and hence
the address as before." -/
theorem relevant_le (E : D.PaidBits) (g : Word N → Bool)
    (h : (D.protocol J).Directional (.total g) ε) :
    (1 - 2 * ε) * {j | Relevant g j}.ncard ≤ 2 ^ (E.cost + 1) - 1 :=
  ((D.inspects J).relevant_le h).trans (D.sum_addressWeight_le J E)

theorem gapThreshold_le (E : D.PaidBits) {a b : ℕ} (hab : a < b) (hb : b ≤ N)
    (h : (D.protocol J).Directional (gapThreshold N a b) ε) :
    (1 - 2 * ε) * N / (b - a : ℕ) ≤ 2 ^ (E.cost + 1) - 1 :=
  ((D.inspects J).gapThreshold_le hab hb h).trans (D.sum_addressWeight_le J E)

end PublicDebate

end TrulyConcurrentDebate
