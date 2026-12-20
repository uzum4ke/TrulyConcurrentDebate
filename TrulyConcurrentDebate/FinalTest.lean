module

public import TrulyConcurrentDebate.InitialGraph

/-!
# The final test

The amplified graph is checked by a test that reads the input itself. It picks a random edge and,
with probability `k/(k+1)` for `k` copies, a random copy. It rejects if the constraint on the edge
fails or if the copy disagrees with the input bit that it copies. Dinur has no input to compare
with: her Corollary 4.2 is the PCP theorem without proximity, and this comparison is the
formalisation's own device, as in the plan for proximity in `ROADMAP.md`.

The test rejects with probability at least the fraction of violated edges, and at least half the
distance of the copies from the input. If the input is at distance at least `μ` from every
satisfying input, the triangle inequality and the soundness of the graph give rejection with
probability at least `min(ε, β)/4 · μ` (`final_sound`). An assignment that satisfies every edge and
whose copies agree with the input is never rejected (`final_complete`).
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset

/-- A property that holds with probability zero holds nowhere. -/
theorem eq_false_of_prob_eq_zero {α : Type*} [Fintype α] {p : α → Bool} (h : prob p = 0)
    (x : α) : p x = false := by
  by_contra hx
  rw [Bool.not_eq_false] at hx
  have h₁ : (0 : ℝ) < #{x | p x = true} := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have h₂ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have : 0 < prob p := div_pos h₁ h₂
  linarith

/-- A random element of `Option X` lands on `some x` with `q x` with probability at least half the
probability of `q`. -/
theorem half_prob_le_prob_option {X : Type*} [Fintype X] (q : X → Bool) :
    prob q / 2 ≤ prob fun o : Option X => o.elim false q := by
  unfold prob
  have hcount : #{o : Option X | o.elim false q = true} = #{x | q x = true} := by
    rw [card_filter, Fintype.sum_option, card_filter]
    simp only [Option.elim_none, Option.elim_some, Bool.false_eq_true, ↓reduceIte, zero_add]
    rfl
  rw [hcount, Fintype.card_option]
  have hk : #{x | q x = true} ≤ Fintype.card X := card_le_univ _
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | h0
  · have : #{x | q x = true} = 0 := by omega
    simp [this]
  · have hk' : (#{x | q x = true} : ℝ) ≤ Fintype.card X := by exact_mod_cast hk
    have h0' : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast h0
    rw [div_div, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)

namespace CGraph

variable {V E A R : Type*} {m : ℕ} [Fintype E] [Fintype R] (G : CGraph V E A R m)

/-- **The final test**, on an edge and possibly a copy: it rejects if the constraint on the edge
fails, or if the copy disagrees with the input bit that it copies. -/
def finalReject (σ : V → A) (y : Fin m → Bool) (t : E × Option (Fin m × R)) : Bool :=
  !G.holds σ t.1 || t.2.elim false fun j => G.ext j (σ (G.slot j)) != y j.1

theorem unsat_le_finalReject (σ : V → A) (y : Fin m → Bool) :
    G.unsat σ ≤ prob (G.finalReject σ y) := by
  unfold unsat
  rw [← prob_fst (β := Option (Fin m × R))]
  exact prob_mono fun t h => by simp [finalReject, h]

theorem half_dist_le_finalReject [Nonempty E] (σ : V → A) (y : Fin m → Bool) :
    G.dist σ y / 2 ≤ prob (G.finalReject σ y) := by
  refine (half_prob_le_prob_option _).trans ?_
  rw [← prob_snd (α := E)]
  refine prob_mono fun t h => ?_
  simp only [finalReject, Bool.or_eq_true]
  exact Or.inr h

omit [Fintype E] in
/-- The distance between two inputs is at most the sum of their distances from the copies. -/
theorem relDist_le_dist [Nonempty R] (σ : V → A) (y w : Fin m → Bool) :
    relDist y w ≤ G.dist σ y + G.dist σ w := by
  rw [← prob_ne_eq_relDist, ← prob_fst (β := R) (fun i => decide (y i ≠ w i))]
  unfold dist
  refine (prob_mono fun j h => ?_).trans (prob_or_le _ _)
  cases hb : G.ext j (σ (G.slot j)) <;> cases hy : y j.1 <;> cases hw : w j.1 <;> simp_all

/-- **Soundness of the final test**: if the input is at distance at least `μ` from every input in
`S`, every assignment is rejected with probability at least `min(ε, β)/4 · μ`. -/
theorem final_sound [Nonempty E] [Nonempty R] {S : (Fin m → Bool) → Prop} {ε β : ℝ}
    (hs : G.Sound S ε β) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hβ : 0 ≤ β) (σ : V → A) (y : Fin m → Bool)
    {μ : ℝ} (hμ : μ ≤ 1) (hy : ∀ w, S w → μ ≤ relDist y w) :
    min ε β / 4 * μ ≤ prob (G.finalReject σ y) := by
  have hu := G.unsat_le_finalReject σ y
  have hd := G.half_dist_le_finalReject σ y
  have hd₀ := G.dist_nonneg σ y
  have hm₀ : 0 ≤ min ε β := le_min hε hβ
  have hm₁ : min ε β ≤ 1 := (min_le_left _ _).trans hε₁
  rcases le_or_gt μ 0 with h0 | h0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0).trans (prob_nonneg _)
  rcases le_or_gt (μ / 2) (G.dist σ y) with hfar | hnear
  · nlinarith
  · have hw : ∀ w, S w → μ - G.dist σ y ≤ G.dist σ w := fun w hw => by
      linarith [hy w hw, G.relDist_le_dist σ y w]
    have h₁ := hs σ (μ - G.dist σ y) (by linarith) hw
    have h₂ : min ε β * (μ / 2) ≤ min (ε * (μ - G.dist σ y)) β := by
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hε)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans
          (mul_le_of_le_one_right hβ (by linarith))
    nlinarith

/-- **Completeness of the final test**: an assignment that satisfies every edge and whose copies
agree with the input is never rejected. -/
theorem final_complete (σ : V → A) (y : Fin m → Bool) (hu : G.unsat σ = 0) (hd : G.dist σ y = 0)
    (t : E × Option (Fin m × R)) : G.finalReject σ y t = false := by
  have h₁ := eq_false_of_prob_eq_zero hu t.1
  rcases t with ⟨e, _ | j⟩
  · simpa [finalReject] using h₁
  · have h₂ := eq_false_of_prob_eq_zero hd j
    simp_all [finalReject]

end CGraph

/-! ### The final test on the amplified graph of a circuit -/

namespace NGraph

variable {m : ℕ} (C : Circuit m)

/-- The constant of soundness of the final test. -/
noncomputable def finalα : ℝ := min ampε roundβ / 4

theorem finalα_pos : 0 < finalα := by
  unfold finalα
  have := ampε_pos
  have := roundβ_pos
  positivity

theorem nE_next_pos (H : NGraph m) : 0 < H.next.nE := by
  rw [nE_next]
  have h₁ : 0 < H.side := Nat.succ_pos _
  have h₂ := roundD_pos
  have h₃ : 0 < roundT := lt_of_lt_of_le (Nat.two_pow_pos roundb) two_pow_le_roundT
  generalize H.side = s at h₁ ⊢
  generalize roundD = D at h₂ ⊢
  generalize roundT = T at h₃ ⊢
  positivity

theorem nE_iterate_pos {H : NGraph m} (h : 0 < H.nE) (k : ℕ) : 0 < (next^[k] H).nE := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact nE_next_pos _

theorem nE_amplified_pos : 0 < (amplified C).nE :=
  nE_iterate_pos (H := initial C) (by rw [nE_initial]; omega) _

/-- **The final test on the amplified graph is sound**. -/
theorem amplified_sound (σ : Fin (amplified C).nV → Bits) (y : Fin m → Bool) {μ : ℝ}
    (hμ : μ ≤ 1) (hy : ∀ w, C.eval w = true → μ ≤ relDist y w) :
    finalα * μ ≤ prob ((amplified C).graph.finalReject σ y) := by
  have h := good_amplified C
  have : Nonempty (Fin (amplified C).nR) := ⟨⟨0, h.copies_pos⟩⟩
  have : Nonempty (Fin (amplified C).nE) := ⟨⟨0, nE_amplified_pos C⟩⟩
  exact (amplified C).graph.final_sound (sound_amplified C) ampε_pos.le ampε_le_one
    roundβ_pos.le σ y hμ hy

end NGraph

end TrulyConcurrentDebate.PCPP
