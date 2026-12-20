module

public import TrulyConcurrentDebate.Table

/-!
# Linearity testing over `GF(2)`

The first step (P1 in the roadmap) towards the proof of Proposition 5.3: Fourier analysis of real
functions on `ι → ZMod 2`, the random subsum principle, the linearity test of Blum, Luby and
Rubinfeld, and self-correction. The proof of the linearity test is the Fourier proof of Bellare,
Coppersmith, Håstad, Kiwi and Sudan: if `F` fails the test on a fraction `r` of the pairs, then `F`
agrees with a linear function except on a fraction at most `r` of the points.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Linearity

open Finset

/-! ### Signs -/

/-- The sign `(-1)^a` of `a ∈ GF(2)`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl

@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h₁₁ : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [sgn, h₁₁]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- `sgn a = 1 - 2 [a ≠ 0]`. -/
theorem sgn_eq (a : ZMod 2) : sgn a = 1 - 2 * (if a ≠ 0 then 1 else 0) := by
  unfold sgn
  by_cases h : a = 0 <;> norm_num [h]

theorem add_ne_zero_iff {a b : ZMod 2} : a + b ≠ 0 ↔ a ≠ b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

theorem add_self_eq_zero (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_cases a with rfl | rfl <;> decide

/-- A sum of signs counts the points where the value is nonzero. -/
theorem sum_sgn {α : Type*} [Fintype α] (x : α → ZMod 2) :
    ∑ a, sgn (x a) = Fintype.card α - 2 * (#{a | x a ≠ 0} : ℝ) := by
  simp only [sgn_eq, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
  congr 2
  rw [sum_boole]

/-! ### Vectors over `GF(2)` -/

theorem add_eq_zero_iff_eq {ι : Type*} {g f : ι → ZMod 2} : g + f = 0 ↔ g = f := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    simp only [Pi.add_apply, Pi.zero_apply] at this
    by_contra hne
    exact (add_ne_zero_iff.mpr hne) this
  · rintro rfl
    funext j
    exact add_self_eq_zero (g j)

variable {ι : Type*} [Fintype ι]

/-- The inner product of two vectors over `GF(2)`. -/
def dot (S f : ι → ZMod 2) : ZMod 2 := ∑ i, S i * f i

theorem dot_add (S f g : ι → ZMod 2) : dot S (f + g) = dot S f + dot S g := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem add_dot (S T f : ι → ZMod 2) : dot (S + T) f = dot S f + dot T f := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

theorem dot_comm (S f : ι → ZMod 2) : dot S f = dot f S := by
  simp only [dot, mul_comm]

@[simp] theorem dot_zero (S : ι → ZMod 2) : dot S 0 = 0 := by simp [dot]

@[simp] theorem zero_dot (f : ι → ZMod 2) : dot 0 f = 0 := by simp [dot]

variable [DecidableEq ι]

theorem single_dot (i : ι) (f : ι → ZMod 2) : dot (Pi.single i 1) f = f i := by
  simp [dot, Pi.single_apply]

theorem card_vec_pos : (0 : ℝ) < Fintype.card (ι → ZMod 2) := by
  exact_mod_cast Fintype.card_pos

/-- The **random subsum principle**, as a sum of characters: the characters `S ↦ (-1)^⟨S, u⟩` sum
to zero unless `u = 0`. -/
theorem sum_sgn_dot (u : ι → ZMod 2) :
    ∑ S, sgn (dot S u) = if u = 0 then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  split_ifs with hu
  · subst hu
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hi' : u i = 1 := (zmod_two_cases (u i)).resolve_left hi
    have hshift : ∑ S : ι → ZMod 2, sgn (dot (S + Pi.single i 1) u) = ∑ S, sgn (dot S u) := by
      simpa using
        Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : ι → ZMod 2)) fun S => sgn (dot S u)
    have hneg : ∑ S : ι → ZMod 2, sgn (dot (S + Pi.single i 1) u) = -∑ S, sgn (dot S u) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [add_dot, single_dot, hi', sgn_add, sgn_one]
      ring
    linarith

/-- The **random subsum principle**: a nonzero vector has a nonzero inner product with exactly half
of all vectors. -/
theorem card_dot_ne_zero {u : ι → ZMod 2} (hu : u ≠ 0) :
    2 * (#{S | dot S u ≠ 0} : ℝ) = Fintype.card (ι → ZMod 2) := by
  have h := sum_sgn_dot u
  simp only [hu, ↓reduceIte, sum_sgn] at h
  linarith

/-- Two different linear functions differ on half of the points. -/
theorem card_dot_ne {S T : ι → ZMod 2} (h : S ≠ T) :
    2 * (#{f | dot S f ≠ dot T f} : ℝ) = Fintype.card (ι → ZMod 2) := by
  have hST : S + T ≠ 0 := fun h' => h (add_eq_zero_iff_eq.mp h')
  rw [← card_dot_ne_zero hST]
  congr 3
  ext f
  simp only [mem_filter, mem_univ, true_and]
  rw [dot_comm f, add_dot, add_ne_zero_iff]

/-! ### Fourier analysis -/

/-- The Fourier coefficient of `G` at `S`. -/
noncomputable def coeff (G : (ι → ZMod 2) → ℝ) (S : ι → ZMod 2) : ℝ :=
  (∑ f, G f * sgn (dot S f)) / Fintype.card (ι → ZMod 2)

theorem sum_mul_sgn (G : (ι → ZMod 2) → ℝ) (S : ι → ZMod 2) :
    ∑ f, G f * sgn (dot S f) = Fintype.card (ι → ZMod 2) * coeff G S := by
  have := card_vec_pos (ι := ι)
  rw [coeff]
  field_simp

/-- **Fourier inversion**. -/
theorem inversion (G : (ι → ZMod 2) → ℝ) (f : ι → ZMod 2) :
    ∑ S, coeff G S * sgn (dot S f) = G f := by
  have hN := card_vec_pos (ι := ι)
  have key : ∀ g, ∑ S, G g * sgn (dot S g) * sgn (dot S f) =
      if g = f then G g * Fintype.card (ι → ZMod 2) else 0 := by
    intro g
    have h := sum_sgn_dot (g + f)
    simp only [add_eq_zero_iff_eq] at h
    calc ∑ S, G g * sgn (dot S g) * sgn (dot S f) = G g * ∑ S, sgn (dot S (g + f)) := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ => ?_
          rw [dot_add, sgn_add]
          ring
      _ = _ := by rw [h]; split_ifs <;> simp
  calc ∑ S, coeff G S * sgn (dot S f)
      = (∑ g, ∑ S, G g * sgn (dot S g) * sgn (dot S f)) / Fintype.card (ι → ZMod 2) := by
        simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul]
        rw [sum_comm]
    _ = G f := by
        simp only [key, sum_ite_eq', mem_univ, ↓reduceIte]
        field_simp

/-- **Parseval's identity**. -/
theorem sum_coeff_sq (G : (ι → ZMod 2) → ℝ) :
    ∑ S, coeff G S ^ 2 = (∑ f, G f ^ 2) / Fintype.card (ι → ZMod 2) := by
  have hN := card_vec_pos (ι := ι)
  calc ∑ S, coeff G S ^ 2 = ∑ S, coeff G S * ((∑ f, G f * sgn (dot S f)) /
        Fintype.card (ι → ZMod 2)) := by
        refine sum_congr rfl fun S _ => ?_
        rw [sq]
        rfl
    _ = (∑ f, G f * ∑ S, coeff G S * sgn (dot S f)) / Fintype.card (ι → ZMod 2) := by
        simp only [mul_div_assoc', ← sum_div, mul_sum]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun f _ => sum_congr rfl fun S _ => ?_
        ring
    _ = _ := by
        simp only [inversion, sq]

/-- The correlation of `G` along the linearity test is the sum of the cubes of its coefficients. -/
theorem sum_mul_mul (G : (ι → ZMod 2) → ℝ) :
    ∑ f, ∑ g, G f * G g * G (f + g) =
      (Fintype.card (ι → ZMod 2) : ℝ) ^ 2 * ∑ S, coeff G S ^ 3 := by
  calc ∑ f, ∑ g, G f * G g * G (f + g)
      = ∑ f, ∑ g, ∑ S, coeff G S * (G f * sgn (dot S f)) * (G g * sgn (dot S g)) := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
        rw [← inversion G (f + g), mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [dot_add, sgn_add]
        ring
    _ = ∑ S, ∑ f, ∑ g, coeff G S * (G f * sgn (dot S f)) * (G g * sgn (dot S g)) :=
        (sum_congr rfl fun f _ => sum_comm).trans sum_comm
    _ = ∑ S, coeff G S * (∑ f, G f * sgn (dot S f)) * (∑ g, G g * sgn (dot S g)) := by
        refine sum_congr rfl fun S _ => ?_
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun g _ => ?_
        ring
    _ = _ := by
        simp only [sum_mul_sgn, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        ring

/-! ### The linearity test -/

/-- The fraction of pairs `(f, g)` on which `F` fails the linearity test
`F f + F g = F (f + g)`. -/
noncomputable def blrReject (F : (ι → ZMod 2) → ZMod 2) : ℝ :=
  (#{p : (ι → ZMod 2) × (ι → ZMod 2) | F p.1 + F p.2 ≠ F (p.1 + p.2)} : ℝ) /
    (Fintype.card (ι → ZMod 2) : ℝ) ^ 2

/-- The Fourier coefficient of the signs of `F` at `S` measures the distance from `dot S`. -/
theorem coeff_sgn (F : (ι → ZMod 2) → ZMod 2) (S : ι → ZMod 2) :
    coeff (fun f => sgn (F f)) S = 1 - 2 * relDist F (dot S) := by
  have hN := card_vec_pos (ι := ι)
  have h : ∑ f, sgn (F f) * sgn (dot S f) = ∑ f, sgn (F f + dot S f) := by
    simp only [sgn_add]
  rw [coeff, h, sum_sgn, relDist]
  simp only [add_ne_zero_iff]
  field_simp

/-- **The linearity test** (Blum, Luby and Rubinfeld, with the analysis of Bellare, Coppersmith,
Håstad, Kiwi and Sudan). Some linear function agrees with `F` except on a fraction of the points at
most the rejection probability of the test. -/
theorem exists_relDist_le_blrReject (F : (ι → ZMod 2) → ZMod 2) :
    ∃ S, relDist F (dot S) ≤ blrReject F := by
  have hN := card_vec_pos (ι := ι)
  set G : (ι → ZMod 2) → ℝ := fun f => sgn (F f) with hG
  obtain ⟨S, -, hS⟩ := (univ : Finset (ι → ZMod 2)).exists_max_image (coeff G) univ_nonempty
  refine ⟨S, ?_⟩
  -- Parseval: the squares sum to one
  have hsq : ∑ T, coeff G T ^ 2 = 1 := by
    rw [sum_coeff_sq]
    simp only [hG, sq, sgn_mul_self, sum_const, card_univ, nsmul_eq_mul, mul_one]
    field_simp
  -- the cubes sum to at most the largest coefficient
  have hcube : ∑ T, coeff G T ^ 3 ≤ coeff G S := by
    calc ∑ T, coeff G T ^ 3 ≤ ∑ T, coeff G S * coeff G T ^ 2 := by
          refine sum_le_sum fun T _ => ?_
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_right (hS T (mem_univ T)) (sq_nonneg _)
      _ = coeff G S := by rw [← mul_sum, hsq, mul_one]
  -- the correlation counts the rejected pairs
  have hcorr : ∑ f, ∑ g, G f * G g * G (f + g) =
      (Fintype.card (ι → ZMod 2) : ℝ) ^ 2 -
        2 * (#{p : (ι → ZMod 2) × (ι → ZMod 2) | F p.1 + F p.2 ≠ F (p.1 + p.2)} : ℝ) := by
    have h₁ : ∀ f g, G f * G g * G (f + g) = sgn (F f + F g + F (f + g)) := by
      intro f g
      simp only [hG, sgn_add]
    have h₂ := sum_sgn fun p : (ι → ZMod 2) × (ι → ZMod 2) => F p.1 + F p.2 + F (p.1 + p.2)
    beta_reduce at h₂
    have h₃ : #{p : (ι → ZMod 2) × (ι → ZMod 2) | F p.1 + F p.2 + F (p.1 + p.2) ≠ 0} =
        #{p : (ι → ZMod 2) × (ι → ZMod 2) | F p.1 + F p.2 ≠ F (p.1 + p.2)} := by
      congr 1
      ext p
      simp only [mem_filter, mem_univ, true_and, add_ne_zero_iff]
    simp only [h₁]
    rw [← Fintype.sum_prod_type' (f := fun f g => sgn (F f + F g + F (f + g))), h₂, h₃,
      Fintype.card_prod, Nat.cast_mul, sq]
  have hS' := coeff_sgn F S
  rw [← hG] at hS'
  have := sum_mul_mul G
  rw [hcorr] at this
  rw [blrReject, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hcube (sq_nonneg (Fintype.card (ι → ZMod 2) : ℝ))]

/-! ### Self-correction -/

theorem card_filter_add_left {α : Type*} [AddGroup α] [Fintype α] (u : α) (p : α → Prop)
    [DecidablePred p] : #{h | p (u + h)} = #{h | p h} := by
  refine card_bij (fun h _ => u + h) (fun h hh => by simpa using hh)
    (fun a _ b _ h => by simpa using h) fun b hb => ⟨-u + b, by simpa using hb, by simp⟩

/-- **Self-correction**: if `F` is close to `dot S`, then for every point `u` and a random `h`,
`F (u + h) + F h = dot S u` except with probability twice the distance. -/
theorem selfCorrect (F : (ι → ZMod 2) → ZMod 2) (S u : ι → ZMod 2) :
    (#{h | F (u + h) + F h ≠ dot S u} : ℝ) / Fintype.card (ι → ZMod 2) ≤
      2 * relDist F (dot S) := by
  have hN := card_vec_pos (ι := ι)
  have hsub : (univ.filter fun h => F (u + h) + F h ≠ dot S u) ⊆
      (univ.filter fun h => F (u + h) ≠ dot S (u + h)) ∪ univ.filter fun h => F h ≠ dot S h := by
    intro h
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro hne
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    rw [hc.1, hc.2, dot_add, add_assoc, add_self_eq_zero, add_zero] at hne
    exact hne rfl
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ : #{h | F (u + h) ≠ dot S (u + h)} = #{h | F h ≠ dot S h} :=
    card_filter_add_left u fun h => F h ≠ dot S h
  rw [h₁] at hcard
  rw [relDist, div_le_iff₀ hN]
  have : (#{h | F (u + h) + F h ≠ dot S u} : ℝ) ≤ 2 * #{h | F h ≠ dot S h} := by
    exact_mod_cast (by omega : #{h | F (u + h) + F h ≠ dot S u} ≤ 2 * #{h | F h ≠ dot S h})
  calc (#{h | F (u + h) + F h ≠ dot S u} : ℝ) ≤ 2 * #{h | F h ≠ dot S h} := this
    _ = _ := by field_simp

end Linearity

end TrulyConcurrentDebate
