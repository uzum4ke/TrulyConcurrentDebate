module

public import TrulyConcurrentDebate.TabInitial
public import TrulyConcurrentDebate.Machine.Sampling

/-!
# The sizes of the tables of the rounds

The numbers of vertices, edges and copies grow by at most a constant factor in each round, so after
`k = log |E(G0)|` rounds they are polynomial in those of the first graph, and so are the sizes of
the tables. This gives the bounds that the iterations of the rounds on tables need to run in
polynomial time.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Machine

namespace NGraph

variable {m : ℕ}

/-- A measure of the size of a graph: its numbers of vertices, edges and copies. -/
def msize (H : NGraph m) : ℕ := H.nV + H.nE + H.nR + 1

/-- The growth factor of `msize` in a round. -/
noncomputable def roundG : ℕ := 2 * roundF + 2 * 2 ^ roundb + 1

theorem nR_clones_le {H : NGraph m} (h : H.Good) : H.nR * H.clones ≤ H.nR + 2 * H.nE := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : H.clones = 1 := by simp [clones, cloneCount]
    rw [this]
    omega
  · have h₁ := clones_le h
    simp only [Fintype.card_fin] at h₁
    have h₂ : H.nR * H.clones ≤ m * H.nR * H.clones :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm)
    omega

theorem msize_next_le {H : NGraph m} (h : H.Good) : H.next.msize ≤ roundG * H.msize := by
  have h₁ := nE_next_le h
  have h₂ := nV_next_le h
  have h₃ : H.next.nR = H.nR * H.clones * 2 ^ roundb := rfl
  have h₄ := nR_clones_le h
  unfold msize roundG
  rw [h₃]
  generalize roundF = F at h₁ h₂ ⊢
  generalize 2 ^ roundb = B
  generalize H.nR * H.clones = q at h₄ ⊢
  generalize H.next.nV = a at h₂ ⊢
  generalize H.next.nE = b at h₁ ⊢
  calc a + b + q * B + 1 ≤ F * (H.nE + 1) + F * (H.nE + 1) + (H.nR + 2 * H.nE) * B + 1 := by
        gcongr
    _ ≤ (2 * F + 2 * B + 1) * (H.nV + H.nE + H.nR + 1) := by nlinarith

theorem msize_iterate_le {H : NGraph m} (h : H.Good) (k : ℕ) :
    (next^[k] H).msize ≤ roundG ^ k * H.msize := by
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    calc (next^[k] H.next).msize ≤ roundG ^ k * H.next.msize := ih h.next
      _ ≤ roundG ^ k * (roundG * H.msize) := Nat.mul_le_mul_left _ (msize_next_le h)
      _ = roundG ^ k * roundG * H.msize := by ring

theorem roundG_pow_le {k n : ℕ} (hk : k ≤ Nat.clog 2 n) (hn : 0 < n) :
    roundG ^ k ≤ (2 * n) ^ roundG := by
  have h₁ : 1 ≤ roundG := by unfold roundG; omega
  calc roundG ^ k ≤ roundG ^ Nat.clog 2 n := Nat.pow_le_pow_right h₁ hk
    _ ≤ (2 ^ roundG) ^ Nat.clog 2 n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = (2 ^ Nat.clog 2 n) ^ roundG := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 * n) ^ roundG := Nat.pow_le_pow_left (two_pow_clog_lt hn).le _

/-- **The size of the graphs of the rounds**: after at most `log |E(G0)|` rounds, `msize` is at
most `(2 |E(G0)|)^roundG · msize G0`. -/
theorem msize_rounds_le {H : NGraph m} (h : H.Good) {k : ℕ} (hk : k ≤ Nat.clog 2 H.nE)
    (hn : 0 < H.nE) : (next^[k] H).msize ≤ (2 * H.nE) ^ roundG * H.msize :=
  (msize_iterate_le h k).trans (Nat.mul_le_mul_right _ (roundG_pow_le hk hn))

/-! ### The sizes of tables -/

/-- The bound on the sizes of tables. -/
noncomputable def tabBound (m M : ℕ) : ℕ := 64 * (m + M + Nat.card Con + 2) ^ 2

theorem size_tab_le (H : NGraph m) (hc : m * H.nR ≤ H.nE) :
    Machine.size H.tab ≤ tabBound m H.msize := by
  have hE : ∀ p ∈ H.tab.2.1, Machine.size p ≤ 4 * H.nV + Nat.card Con + 6 := by
    intro p hp
    simp only [tab, List.mem_ofFn] at hp
    obtain ⟨e, rfl⟩ := hp
    have h₁ := (H.graph.src e).isLt
    have h₂ := (H.graph.tgt e).isLt
    have h₃ := FCode.size_le (⟨H.graph.con e⟩ : FCode Con)
    rw [← Nat.card_eq_fintype_card] at h₃
    simp only [size_prod, size_nat]
    generalize Nat.card Con = c at h₃ ⊢
    generalize Machine.size (⟨H.graph.con e⟩ : FCode Con) = s at h₃ ⊢
    omega
  have hS : ∀ p ∈ H.tab.2.2, Machine.size p ≤ H.nV + 1 := by
    intro p hp
    simp only [tab, List.mem_ofFn] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [size_nat]
    have := (H.graph.slot (finProdFinEquiv.symm c)).isLt
    omega
  have h₁ := size_list_le hE
  have h₂ := size_list_le hS
  have hl₁ : H.tab.2.1.length = H.nE := by simp [tab]
  have hl₂ : H.tab.2.2.length = m * H.nR := by simp [tab]
  rw [hl₁] at h₁
  rw [hl₂] at h₂
  have hsplit : Machine.size H.tab = 2 * (2 * (m + 1) + (2 * (H.nV + 1) + (2 * (H.nE + 1) +
      (H.nR + 1) + 1) + 1) + 1) + (2 * Machine.size H.tab.2.1 + Machine.size H.tab.2.2 + 1) +
      1 := by
    simp only [tab, size_prod, size_nat]
  rw [hsplit]
  unfold tabBound msize
  generalize Machine.size H.tab.2.1 = a at h₁ ⊢
  generalize Machine.size H.tab.2.2 = b at h₂ ⊢
  generalize Nat.card Con = c at h₁ ⊢
  generalize H.nV = v at h₁ h₂ ⊢
  generalize H.nE = e at h₁ hc ⊢
  generalize H.nR = r at h₂ hc ⊢
  generalize m * r = q at h₂ hc
  have hq : q * (2 * (v + 1) + 2) ≤ e * (2 * (v + 1) + 2) := Nat.mul_le_mul_right _ hc
  nlinarith [Nat.zero_le (e * v), Nat.zero_le (e * c), Nat.zero_le (m * v)]

theorem size_sTab_le {n : ℕ} (σ : Fin n → Bits) :
    Machine.size (sTab σ) ≤ n * (2 * Nat.card Bits + 2) + 1 := by
  refine (size_list_le (m := Nat.card Bits) fun a _ => ?_).trans ?_
  · rw [Nat.card_eq_fintype_card]
    exact FCode.size_le a
  · rw [length_sTab]

end NGraph

end TrulyConcurrentDebate.PCPP
