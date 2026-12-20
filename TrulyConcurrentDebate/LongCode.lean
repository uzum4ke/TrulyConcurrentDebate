module

public import TrulyConcurrentDebate.Linearity
public import TrulyConcurrentDebate.Fraction

/-!
# An assignment tester from the long code

Step P2 in the roadmap. Dinur's composition (her Lemma 3.5) uses an *assignment tester* (her
Definition 3.1): tests on the input bits of a predicate and on an auxiliary proof, with perfect
completeness and rejection `Ω(δ)` when the input is `δ`-far from every satisfying input. The size of
the tester does not matter, because it is applied to predicates of constant size.

Her Section 6 builds one from the long code. This file builds one from the long code and the
linearity test. The proof is a table `A` on all functions `f : {0,1}^s → GF(2)`, meant to be the
long code `f ↦ f b` of a satisfying input `b`. Through self-correction, five tests check that `A` is
linear, that it is multiplicative, that it is not zero, that its point satisfies the predicate, and
that its point is the input. A linear table is `f ↦ Σ_{x ∈ S} f x` for a set `S` of points; it is
multiplicative exactly when `S` has at most one point.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace LongCode

open Finset Linearity

variable {s : ℕ}

/-- The points: words of `s` bits. -/
abbrev Pt (s : ℕ) := Fin s → Bool

/-- Functions from points to `GF(2)`, the coordinates of the long code. -/
abbrev Fn (s : ℕ) := Pt s → ZMod 2

/-- A bit as an element of `GF(2)`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

/-- The predicate as a function. -/
def indicator (ψ : Pt s → Bool) : Fn s := fun x => bit (ψ x)

/-- The coordinate function `x ↦ x_i`. -/
def coord (i : Fin s) : Fn s := fun x => bit (x i)

/-- The long code of a point: the table `f ↦ f b`. -/
def code (b : Pt s) (f : Fn s) : ZMod 2 := f b

/-- Self-correction of the table `A` at `u` with the shift `h`. -/
def sc (A : Fn s → ZMod 2) (u h : Fn s) : ZMod 2 := A (u + h) + A h

theorem add_add_cancel (x y : ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_eq_zero, add_zero]

theorem sc_code (b : Pt s) (u h : Fn s) : sc (code b) u h = u b := by
  simp only [sc, code, Pi.add_apply, add_add_cancel]

/-! ### The five tests -/

/-- Linearity. -/
def test₁ (A : Fn s → ZMod 2) (q : Fn s × Fn s) : Bool :=
  decide (A q.1 + A q.2 = A (q.1 + q.2))

/-- Multiplicativity, through self-correction. -/
def test₂ (A : Fn s → ZMod 2) (q : Fn s × (Fn s × (Fn s × (Fn s × Fn s)))) : Bool :=
  decide (sc A (q.1 * q.2.1) q.2.2.1 = sc A q.1 q.2.2.2.1 * sc A q.2.1 q.2.2.2.2)

/-- The table is not zero: the constant function `1` has the value `1`. -/
def test₃ (A : Fn s → ZMod 2) (h : Fn s) : Bool := decide (sc A 1 h = 1)

/-- The point satisfies the predicate: `f` and `f ψ` have the same value. -/
def test₄ (ψ : Pt s → Bool) (A : Fn s → ZMod 2) (q : Fn s × (Fn s × Fn s)) : Bool :=
  decide (sc A q.1 q.2.1 = sc A (q.1 * indicator ψ) q.2.2)

/-- The point is the input: the coordinate function `x ↦ x_i` has the value `a_i`. -/
def test₅ (a : Pt s) (A : Fn s → ZMod 2) (q : Fin s × Fn s) : Bool :=
  decide (bit (a q.1) = sc A (coord q.1) q.2)

/-- The rejection probability of the tester: the average of the rejection probabilities of the five
tests. -/
noncomputable def reject (ψ : Pt s → Bool) (a : Pt s) (A : Fn s → ZMod 2) : ℝ :=
  (prob (fun q => !test₁ A q) + prob (fun q => !test₂ A q) + prob (fun h => !test₃ A h) +
    prob (fun q => !test₄ ψ A q) + prob (fun q => !test₅ a A q)) / 5

/-! ### Completeness -/

theorem test₁_code (b : Pt s) (q : Fn s × Fn s) : test₁ (code b) q = true := by
  simp [test₁, code]

theorem test₂_code (b : Pt s) (q : Fn s × (Fn s × (Fn s × (Fn s × Fn s)))) :
    test₂ (code b) q = true := by
  simp [test₂, sc_code]

theorem test₃_code (b : Pt s) (h : Fn s) : test₃ (code b) h = true := by
  simp [test₃, sc_code]

theorem test₄_code {ψ : Pt s → Bool} {b : Pt s} (hb : ψ b = true) (q : Fn s × (Fn s × Fn s)) :
    test₄ ψ (code b) q = true := by
  simp [test₄, sc_code, indicator, bit, hb]

theorem test₅_code (b : Pt s) (q : Fin s × Fn s) : test₅ b (code b) q = true := by
  simp [test₅, sc_code, coord]

/-- **Completeness**: the long code of a satisfying input passes every test. -/
theorem reject_code {ψ : Pt s → Bool} {b : Pt s} (hb : ψ b = true) : reject ψ b (code b) = 0 := by
  simp only [reject]
  rw [prob_eq_zero fun q => by simp [test₁_code], prob_eq_zero fun q => by simp [test₂_code],
    prob_eq_zero fun q => by simp [test₃_code], prob_eq_zero fun q => by simp [test₄_code hb],
    prob_eq_zero fun q => by simp [test₅_code]]
  norm_num

/-! ### Soundness -/

theorem blrReject_eq (A : Fn s → ZMod 2) : blrReject A = prob fun q => !test₁ A q := by
  rw [blrReject, prob, Fintype.card_prod, Nat.cast_mul, ← sq]
  congr 3

/-- Self-correction as a fraction. -/
theorem prob_sc_ne (A : Fn s → ZMod 2) (S u : Fn s) :
    prob (fun h => decide (sc A u h ≠ dot S u)) ≤ 2 * relDist A (dot S) := by
  simp only [prob, sc]
  exact selfCorrect A S u

theorem dot_single_right (S : Fn s) (b : Pt s) : dot S (Pi.single b 1) = S b := by
  rw [dot_comm, single_dot]

/-- Half of the functions take the value `1` at a point. -/
theorem prob_apply_ne_zero (b : Pt s) : prob (fun f : Fn s => decide (f b ≠ 0)) = 1 / 2 := by
  have h := card_dot_ne_zero (ι := Pt s) (u := Pi.single b 1) (by
    intro h
    have := congrFun h b
    simp at this)
  have hN : (0 : ℝ) < Fintype.card (Fn s) := card_vec_pos
  simp only [dot_single_right] at h
  unfold prob
  rw [div_eq_iff hN.ne']
  have h' : #{f : Fn s | decide (f b ≠ 0) = true} = #{S : Fn s | S b ≠ 0} := by
    congr 1
  rw [h']
  linarith

/-- If `S` contains two different points, then `dot S (f * g)` and `dot S f * dot S g` differ for
at least a quarter of the pairs `(f, g)`. -/
theorem quarter_le_prob_mul (S : Fn s) {x y : Pt s} (hxy : x ≠ y) (hx : S x = 1) (hy : S y = 1) :
    1 / 4 ≤ prob fun q : Fn s × Fn s => decide (dot S (q.1 * q.2) ≠ dot S q.1 * dot S q.2) := by
  have hN : (0 : ℝ) < Fintype.card (Fn s) := card_vec_pos
  -- the bilinear form in `g` for a fixed `f`
  let u : Fn s → Fn s := fun f z => S z * (f z + dot S f)
  have hu : ∀ f g, dot S (f * g) + dot S f * dot S g = dot g (u f) := by
    intro f g
    simp only [u, dot, Pi.mul_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    ring
  have hfib : ∀ f, prob (fun g : Fn s => decide (dot S (f * g) ≠ dot S f * dot S g)) =
      if u f = 0 then 0 else 1 / 2 := by
    intro f
    have hcongr : ∀ g : Fn s, decide (dot S (f * g) ≠ dot S f * dot S g) =
        decide (dot g (u f) ≠ 0) := by
      intro g
      exact decide_eq_decide.mpr (by rw [← hu, add_ne_zero_iff])
    rw [prob_congr hcongr]
    split_ifs with h0
    · exact prob_eq_zero fun g => by simp [h0]
    · have := card_dot_ne_zero h0
      unfold prob
      rw [div_eq_iff hN.ne']
      have h' : #{g : Fn s | decide (dot g (u f) ≠ 0) = true} =
          #{S : Fn s | dot S (u f) ≠ 0} := by
        congr 1
      rw [h']
      linarith
  -- at least half of the `f` give a nonzero form
  have hflip : ∀ f, u f = 0 → u (f + Pi.single x 1) ≠ 0 := by
    intro f hf h'
    have hfx : f x + dot S f = 0 := by
      have := congrFun hf x
      simpa [u, hx] using this
    have hfy : f y + dot S f = 0 := by
      have := congrFun hf y
      simpa [u, hy] using this
    have h'y := congrFun h' y
    simp only [u, Pi.add_apply, Pi.single_eq_of_ne hxy.symm, add_zero, dot_add,
      dot_single_right, hx, hy, one_mul, Pi.zero_apply] at h'y
    rw [← add_assoc, hfy, zero_add] at h'y
    exact one_ne_zero h'y
  have hcount : (Fintype.card (Fn s) : ℝ) ≤ 2 * #{f : Fn s | u f ≠ 0} := by
    have hinj : #{f : Fn s | u f = 0} ≤ #{f : Fn s | u f ≠ 0} := by
      refine card_le_card_of_injOn (fun f => f + Pi.single x 1) (fun f hf => ?_)
        (fun f _ g _ h => add_right_cancel h)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      exact hflip f hf
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fn s))) fun f => u f = 0
    have hne : #(univ.filter fun f : Fn s => ¬u f = 0) = #{f : Fn s | u f ≠ 0} := rfl
    rw [card_univ, hne] at htot
    have : Fintype.card (Fn s) ≤ 2 * #{f : Fn s | u f ≠ 0} := by omega
    exact_mod_cast this
  rw [prob_prod]
  simp only [hfib]
  rw [le_div_iff₀ hN, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have h' : #(univ.filter fun f : Fn s => ¬u f = 0) = #{f : Fn s | u f ≠ 0} := rfl
  rw [h']
  linarith

/-- **Soundness** of the long-code tester: if every satisfying point is at relative distance at
least `μ ≤ 1` from the input, every table is rejected with probability at least `μ / 160`. With no
satisfying point this holds for `μ = 1`. -/
theorem reject_ge (hs : 0 < s) (ψ : Pt s → Bool) (a : Pt s) (A : Fn s → ZMod 2) {μ : ℝ}
    (hμ : μ ≤ 1) (hdist : ∀ b, ψ b = true → μ ≤ relDist a b) : μ / 160 ≤ reject ψ a A := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨S, -, hS⟩ :=
    (univ : Finset (Fn s)).exists_min_image (fun S => relDist A (dot S)) univ_nonempty
  set η := relDist A (dot S) with hη
  have hη0 : 0 ≤ η := relDist_nonneg _ _
  have h₁ : η ≤ prob fun q => !test₁ A q := by
    obtain ⟨T, hT⟩ := exists_relDist_le_blrReject A
    rw [← blrReject_eq]
    exact (hS T (mem_univ T)).trans hT
  have hr₂ := prob_nonneg fun q => !test₂ A q
  have hr₃ := prob_nonneg fun h => !test₃ A h
  have hr₄ := prob_nonneg fun q => !test₄ ψ A q
  have hr₅ := prob_nonneg fun q => !test₅ a A q
  unfold reject
  by_cases hbig : 1 / 32 ≤ η
  · linarith
  rw [not_le] at hbig
  -- the bad events of self-correction
  have hsc : ∀ u, prob (fun h => decide (sc A u h ≠ dot S u)) ≤ 2 * η := prob_sc_ne A S
  by_cases hS0 : S = 0
  · -- the table is close to zero: the third test
    have h₃ : 1 - 2 * η ≤ prob fun h => !test₃ A h := by
      have := sub_le_prob (p := fun h => !test₃ A h) (q := fun _ => true)
        (r := fun h => decide (sc A 1 h ≠ dot S 1)) fun h _ => by
          by_cases hb : sc A 1 h = dot S 1
          · left
            simp [test₃, hb, hS0]
          · right
            simpa using hb
      rw [prob_const] at this
      simp only [↓reduceIte] at this
      linarith [hsc 1]
    linarith
  by_cases hsingle : ∃ b, S = Pi.single b 1
  · obtain ⟨b, hb⟩ := hsingle
    have hdotS : ∀ f, dot S f = f b := fun f => by rw [hb, single_dot]
    by_cases hψ : ψ b = true
    · -- the point satisfies the predicate: the fifth test
      have h₅ : μ - 2 * η ≤ prob fun q => !test₅ a A q := by
        have hE : prob (fun q : Fin s × Fn s => decide (a q.1 ≠ b q.1)) = relDist a b := by
          rw [prob_eq_fst (q := fun i => decide (a i ≠ b i)) fun _ _ => rfl,
            prob_ne_eq_relDist]
        have hbad : prob (fun q : Fin s × Fn s =>
            decide (sc A (coord q.1) q.2 ≠ dot S (coord q.1))) ≤ 2 * η :=
          prob_prod_le (by positivity) fun i => hsc (coord i)
        have := sub_le_prob (p := fun q => !test₅ a A q)
          (q := fun q : Fin s × Fn s => decide (a q.1 ≠ b q.1))
          (r := fun q => decide (sc A (coord q.1) q.2 ≠ dot S (coord q.1))) fun q hq => by
            by_cases hc : sc A (coord q.1) q.2 = dot S (coord q.1)
            · left
              simp only [test₅, hc, hdotS, coord, decide_eq_true_eq] at hq ⊢
              simpa using fun h => hq (bit_injective h)
            · right
              simpa using hc
        linarith [hdist b hψ]
      have : μ / 160 ≤ ((prob fun q => !test₁ A q) + prob fun q => !test₅ a A q) / 5 := by
        rcases le_total (μ / 4) η with h | h <;> linarith
      linarith
    · -- the point does not satisfy the predicate: the fourth test
      have hψ' : ψ b = false := by simpa using hψ
      have h₄ : 1 / 2 - 4 * η ≤ prob fun q => !test₄ ψ A q := by
        have hE : prob (fun q : Fn s × (Fn s × Fn s) => decide (q.1 b ≠ 0)) = 1 / 2 := by
          rw [prob_eq_fst (q := fun f : Fn s => decide (f b ≠ 0)) fun _ _ => rfl,
            prob_apply_ne_zero]
        have hbad₁ : prob (fun q : Fn s × (Fn s × Fn s) =>
            decide (sc A q.1 q.2.1 ≠ dot S q.1)) ≤ 2 * η :=
          prob_prod_le (by positivity) fun f => by
            rw [prob_eq_fst (q := fun h => decide (sc A f h ≠ dot S f)) fun _ _ => rfl]
            exact hsc f
        have hbad₂ : prob (fun q : Fn s × (Fn s × Fn s) =>
            decide (sc A (q.1 * indicator ψ) q.2.2 ≠ dot S (q.1 * indicator ψ))) ≤ 2 * η :=
          prob_prod_le (by positivity) fun f => by
            rw [prob_eq_snd (q := fun h => decide (sc A (f * indicator ψ) h ≠
              dot S (f * indicator ψ))) fun _ _ => rfl]
            exact hsc _
        have hor := prob_or_le (fun q : Fn s × (Fn s × Fn s) =>
            decide (sc A q.1 q.2.1 ≠ dot S q.1))
          fun q => decide (sc A (q.1 * indicator ψ) q.2.2 ≠ dot S (q.1 * indicator ψ))
        have := sub_le_prob (p := fun q => !test₄ ψ A q)
          (q := fun q : Fn s × (Fn s × Fn s) => decide (q.1 b ≠ 0))
          (r := fun q => decide (sc A q.1 q.2.1 ≠ dot S q.1) ||
            decide (sc A (q.1 * indicator ψ) q.2.2 ≠ dot S (q.1 * indicator ψ))) fun q hq => by
            by_cases hc₁ : sc A q.1 q.2.1 = dot S q.1
            · by_cases hc₂ : sc A (q.1 * indicator ψ) q.2.2 = dot S (q.1 * indicator ψ)
              · left
                simp only [test₄, hc₁, hc₂, hdotS, Pi.mul_apply, indicator, bit, hψ',
                  Bool.false_eq_true, ↓reduceIte, mul_zero, Bool.not_eq_eq_eq_not, Bool.not_true,
                  decide_eq_false_iff_not]
                simpa using hq
              · right
                simp [hc₂]
            · right
              simp [hc₁]
        linarith
      linarith
  · -- the set has two points: the second test
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hS0
    have hx1 : S x = 1 := (zmod_two_cases (S x)).resolve_left hx
    obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ S y ≠ 0 := by
      by_contra hc
      apply hsingle
      refine ⟨x, funext fun z => ?_⟩
      by_cases hz : z = x
      · subst hz
        simp [hx1]
      · have : ¬(z ≠ x ∧ S z ≠ 0) := fun h => hc ⟨z, h⟩
        rw [Pi.single_eq_of_ne hz]
        by_contra hz'
        exact this ⟨hz, hz'⟩
    have hy1 : S y = 1 := (zmod_two_cases (S y)).resolve_left hy
    have h₂ : 1 / 4 - 6 * η ≤ prob fun q => !test₂ A q := by
      have hE : prob (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (dot S (q.1 * q.2.1) ≠ dot S q.1 * dot S q.2.1)) =
          prob fun q : Fn s × Fn s => decide (dot S (q.1 * q.2) ≠ dot S q.1 * dot S q.2) :=
        prob_eq_fst_snd_fst fun _ _ _ => rfl
      have hquarter := quarter_le_prob_mul S hyx.symm hx1 hy1
      have hbad₁ : prob (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (sc A (q.1 * q.2.1) q.2.2.1 ≠ dot S (q.1 * q.2.1))) ≤ 2 * η :=
        prob_prod_le (by positivity) fun f => prob_prod_le (by positivity) fun g => by
          rw [prob_eq_fst (q := fun h => decide (sc A (f * g) h ≠ dot S (f * g)))
            fun _ _ => rfl]
          exact hsc _
      have hbad₂ : prob (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (sc A q.1 q.2.2.2.1 ≠ dot S q.1)) ≤ 2 * η :=
        prob_prod_le (by positivity) fun f => by
          rw [prob_eq_snd (q := fun r : Fn s × (Fn s × Fn s) =>
            decide (sc A f r.2.1 ≠ dot S f)) fun _ _ => rfl,
            prob_eq_snd (q := fun r : Fn s × Fn s => decide (sc A f r.1 ≠ dot S f))
              fun _ _ => rfl,
            prob_eq_fst (q := fun h => decide (sc A f h ≠ dot S f)) fun _ _ => rfl]
          exact hsc f
      have hbad₃ : prob (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (sc A q.2.1 q.2.2.2.2 ≠ dot S q.2.1)) ≤ 2 * η :=
        prob_prod_le (by positivity) fun f => prob_prod_le (by positivity) fun g => by
          rw [prob_eq_snd (q := fun r : Fn s × Fn s => decide (sc A g r.2 ≠ dot S g))
              fun _ _ => rfl,
            prob_eq_snd (q := fun h => decide (sc A g h ≠ dot S g)) fun _ _ => rfl]
          exact hsc g
      have hor₁ := prob_or_le
        (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (sc A (q.1 * q.2.1) q.2.2.1 ≠ dot S (q.1 * q.2.1)))
        fun q => decide (sc A q.1 q.2.2.2.1 ≠ dot S q.1)
      have hor₂ := prob_or_le
        (fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (sc A (q.1 * q.2.1) q.2.2.1 ≠ dot S (q.1 * q.2.1)) ||
            decide (sc A q.1 q.2.2.2.1 ≠ dot S q.1))
        fun q => decide (sc A q.2.1 q.2.2.2.2 ≠ dot S q.2.1)
      have := sub_le_prob (p := fun q => !test₂ A q)
        (q := fun q : Fn s × (Fn s × (Fn s × (Fn s × Fn s))) =>
          decide (dot S (q.1 * q.2.1) ≠ dot S q.1 * dot S q.2.1))
        (r := fun q => (decide (sc A (q.1 * q.2.1) q.2.2.1 ≠ dot S (q.1 * q.2.1)) ||
            decide (sc A q.1 q.2.2.2.1 ≠ dot S q.1)) ||
          decide (sc A q.2.1 q.2.2.2.2 ≠ dot S q.2.1)) fun q hq => by
          by_cases hc₁ : sc A (q.1 * q.2.1) q.2.2.1 = dot S (q.1 * q.2.1)
          · by_cases hc₂ : sc A q.1 q.2.2.2.1 = dot S q.1
            · by_cases hc₃ : sc A q.2.1 q.2.2.2.2 = dot S q.2.1
              · left
                simp only [test₂, hc₁, hc₂, hc₃, Bool.not_eq_eq_eq_not, Bool.not_true,
                  decide_eq_false_iff_not]
                simpa using hq
              · right
                simp [hc₃]
            · right
              simp [hc₂]
          · right
            simp [hc₁]
      linarith
    linarith

end LongCode

end TrulyConcurrentDebate
