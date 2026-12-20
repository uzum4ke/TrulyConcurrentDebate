module

public import TrulyConcurrentDebate.Table

/-!
# Fractions of a finite type

`prob p` is the fraction of the elements of a finite type at which a test `p` holds, the
probability of `p` under the uniform distribution. The PCPP is analysed with these fractions: union
bounds, averages over products and the coordinates of a product.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Finset

section Prob

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The fraction of the elements of a finite type at which a test holds. -/
noncomputable def prob (p : α → Bool) : ℝ := (#{x | p x = true} : ℝ) / Fintype.card α

theorem prob_nonneg (p : α → Bool) : 0 ≤ prob p := by
  unfold prob
  positivity

theorem prob_le_one (p : α → Bool) : prob p ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

theorem prob_mono {p q : α → Bool} (h : ∀ x, p x = true → q x = true) : prob p ≤ prob q := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact h x hx

theorem prob_congr {p q : α → Bool} (h : ∀ x, p x = q x) : prob p = prob q := by
  rw [funext h]

theorem prob_or_le (p q : α → Bool) : prob (fun x => p x || q x) ≤ prob p + prob q := by
  classical
  unfold prob
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (univ.filter fun x => (p x || q x) = true) ⊆
      (univ.filter fun x => p x = true) ∪ univ.filter fun x => q x = true := by
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_union, Bool.or_eq_true]
    exact id
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-- A lower bound from an implication: if `q` implies `p` or `r`, then `prob q - prob r ≤ prob p`.
-/
theorem sub_le_prob {p q r : α → Bool} (h : ∀ x, q x = true → p x = true ∨ r x = true) :
    prob q - prob r ≤ prob p := by
  have := (prob_mono (q := fun x => p x || r x) fun x hx => by
    simpa [Bool.or_eq_true] using h x hx).trans (prob_or_le p r)
  linarith

theorem prob_not (p : α → Bool) [Nonempty α] : prob (fun x => !p x) = 1 - prob p := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => p x = true)
  unfold prob
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN.ne']
  have h' : #{x | (!p x) = true} = #(univ.filter fun x => ¬p x = true) := by
    congr 1
  rw [h', card_univ] at *
  exact_mod_cast (by omega : #(univ.filter fun x => ¬p x = true) + #{x | p x = true} =
    Fintype.card α)

theorem card_filter_prod (p : α × β → Bool) :
    #{z | p z = true} = ∑ x, #{y | p (x, y) = true} := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- The fraction in a product is the average of the fractions in the fibres. -/
theorem prob_prod (p : α × β → Bool) :
    prob p = (∑ x, prob fun y => p (x, y)) / Fintype.card α := by
  unfold prob
  rw [card_filter_prod, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm,
    Nat.cast_sum]

theorem prob_prod_le {p : α × β → Bool} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, prob (fun y => p (x, y)) ≤ c) : prob p ≤ c := by
  rw [prob_prod]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc ∑ x, prob (fun y => p (x, y)) ≤ ∑ _x : α, c := sum_le_sum fun x _ => h x
      _ = c * Fintype.card α := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem le_prob_prod [Nonempty α] {p : α × β → Bool} {c : ℝ}
    (h : ∀ x, c ≤ prob (fun y => p (x, y))) : c ≤ prob p := by
  have h0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [prob_prod, le_div_iff₀ h0]
  calc c * Fintype.card α = ∑ _x : α, c := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun x _ => h x

theorem prob_const [Nonempty α] (b : Bool) : prob (fun _ : α => b) = if b then 1 else 0 := by
  have h0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold prob
  cases b <;> simp [h0.ne']

/-- A test of the first coordinate. -/
theorem prob_fst [Nonempty β] (q : α → Bool) : prob (fun z : α × β => q z.1) = prob q := by
  rw [prob_prod]
  simp only [prob_const]
  unfold prob
  congr 1
  rw [card_filter, Nat.cast_sum]
  simp

/-- A test of the second coordinate. -/
theorem prob_snd [Nonempty α] (q : β → Bool) : prob (fun z : α × β => q z.2) = prob q := by
  have h0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [prob_prod]
  change (∑ _x : α, prob q) / _ = _
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- A test of the first two coordinates of a triple. -/
theorem prob_fst_snd_fst [Nonempty γ] (q : α × β → Bool) :
    prob (fun z : α × (β × γ) => q (z.1, z.2.1)) = prob q := by
  rw [prob_prod, prob_prod q]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  exact prob_fst (fun y => q (x, y))

theorem prob_eq_fst [Nonempty β] {p : α × β → Bool} {q : α → Bool}
    (h : ∀ x y, p (x, y) = q x) : prob p = prob q := by
  rw [← prob_fst (β := β) q]
  congr 1
  funext z
  exact h z.1 z.2

theorem prob_eq_snd [Nonempty α] {p : α × β → Bool} {q : β → Bool}
    (h : ∀ x y, p (x, y) = q y) : prob p = prob q := by
  rw [← prob_snd (α := α) q]
  congr 1
  funext z
  exact h z.1 z.2

theorem prob_eq_fst_snd_fst [Nonempty γ] {p : α × (β × γ) → Bool} {q : α × β → Bool}
    (h : ∀ x y z, p (x, (y, z)) = q (x, y)) : prob p = prob q := by
  rw [← prob_fst_snd_fst (γ := γ) q]
  congr 1
  funext z
  exact h z.1 z.2.1 z.2.2

theorem prob_eq_zero {p : α → Bool} (h : ∀ x, p x = false) : prob p = 0 := by
  unfold prob
  simp [h]

theorem prob_comp_equiv (e : α ≃ β) (q : β → Bool) : prob (fun x => q (e x)) = prob q := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e fun x => by simp

/-- A fraction times the size of the type is a count. -/
theorem prob_mul_card (p : α → Bool) : prob p * Fintype.card α = #{x | p x = true} := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h
    simp
  · field_simp

/-- A count over a sum of types is the sum of the counts over its two parts. -/
theorem card_filter_sum (p : α ⊕ β → Bool) :
    #{x | p x = true} = #{a | p (.inl a) = true} + #{b | p (.inr b) = true} := by
  simp only [card_filter, Fintype.sum_sum_type]

/-- A fraction over a sum of types, weighted by the sizes of the parts. -/
theorem prob_sum_mul (p : α ⊕ β → Bool) :
    prob p * (Fintype.card α + Fintype.card β) =
      prob (fun a => p (.inl a)) * Fintype.card α +
        prob (fun b => p (.inr b)) * Fintype.card β := by
  have h := prob_mul_card p
  rw [Fintype.card_sum, Nat.cast_add] at h
  rw [h, prob_mul_card, prob_mul_card, card_filter_sum, Nat.cast_add]

/-- The relative distance as a fraction. -/
theorem prob_ne_eq_relDist {A : Type*} [DecidableEq A] (f g : α → A) :
    prob (fun x => decide (f x ≠ g x)) = relDist f g := by
  unfold prob relDist
  congr 3

end Prob

end TrulyConcurrentDebate
