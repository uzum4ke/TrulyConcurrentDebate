module

public import TrulyConcurrentDebate.Layers
public import TrulyConcurrentDebate.MatrixGame
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# What a list of first moves determines

Lemma 3.6. If the value of a matrix game has a gap between the middle layers, and few bits certify
every upper bound on an entry, then the dimension is at most quadratic in the length of a move.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-- "An upper certificate at `y` is a set `C ⊆ [h]` such that `x|_C = y|_C` implies
`f(x) ≤ f(y)`." -/
def IsUpperCertificate {h : ℕ} (f : Word h → ℝ) (y : Word h) (C : Finset (Fin h)) : Prop :=
  ∀ x, (∀ j ∈ C, x j = y j) → f x ≤ f y

theorem cast_weight {h : ℕ} (z : Word h) : (weight z : ℝ) = ∑ j, bit (z j) := by
  rw [weight, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by cases z j <;> simp

/-! ### Hidden coordinates that the code determines -/

section Determined

variable {h : ℕ} {Code : Type*}

/-- The words `x'` in the fibre of `(M(x), x|_{Rᶜ})` in the layer of weight `k`. The hidden set `R`
is given by its indicator. -/
def SameFibre (k : ℕ) (M : Word h → Code) (R x x' : Word h) : Prop :=
  weight x' = k ∧ M x' = M x ∧ ∀ i, R i = false → x' i = x i

open Classical in
/-- "The coordinates in `R` constant on the fibre of `(M(x), x|_{Rᶜ})`." Their number is
`F_R(x)`. -/
noncomputable def determined (k : ℕ) (M : Word h → Code) (R x : Word h) : Finset (Fin h) :=
  Finset.univ.filter fun j => R j = true ∧ ∀ x', SameFibre k M R x x' → x' j = x j

variable {k : ℕ} {M : Word h → Code} {R : Word h}

theorem mem_determined {x : Word h} {j : Fin h} : j ∈ determined k M R x ↔
    R j = true ∧ ∀ x', SameFibre k M R x x' → x' j = x j := by
  simp [determined]

theorem determined_eq {x x' : Word h} (hx : weight x = k) (hxx : SameFibre k M R x x') :
    determined k M R x' = determined k M R x := by
  have key {x x' : Word h} (hxx : SameFibre k M R x x') {j : Fin h}
      (hj : ∀ y, SameFibre k M R x y → y j = x j) (y : Word h) (hy : SameFibre k M R x' y) :
      y j = x' j := by
    rw [hj x' hxx, hj y ⟨hy.1, hy.2.1.trans hxx.2.1,
      fun i hi => (hy.2.2 i hi).trans (hxx.2.2 i hi)⟩]
  have hxx' : SameFibre k M R x' x := ⟨hx, hxx.2.1.symm, fun i hi => (hxx.2.2 i hi).symm⟩
  ext j
  rw [mem_determined, mem_determined]
  exact and_congr_right fun _ => ⟨key hxx', key hxx⟩

theorem weight_le_add {x z : Word h} (hz : ∀ i, R i = false → z i = x i) :
    weight z ≤ weight x + weight R := by
  rw [weight, weight, weight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases hR : R i
  · rw [hz i hR]
    exact Nat.le_add_right _ _
  · exact (Bool.toNat_le (z i)).trans (Nat.le_add_left _ _)

/-- "Count the fibres." Replacing the determined bits of `x` by arbitrary ones gives a word within
`|R|` levels of the middle layer, and the code together with that word gives back `x`. -/
theorem sum_two_pow_determined_le [Fintype Code] (hh : 1 ≤ h) (hk : k = mid h ∨ k = mid h - 1)
    (M : Word h → Code) (R : Word h) :
    ∑ x ∈ layer h k, 2 ^ (determined k M R x).card ≤
      Fintype.card Code * ((2 * weight R + 1) * (2 * h.choose k)) := by
  classical
  let near : Finset (Word h) := (Finset.Icc (k - weight R) (k + weight R)).biUnion (layer h)
  have hnear : near.card ≤ (2 * weight R + 1) * (2 * h.choose k) := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_card_nsmul _ _ (2 * h.choose k) fun l _ => ?_).trans ?_)
    · rw [card_layer]
      rcases hk with rfl | rfl
      exacts [(choose_le_two_mul_mid hh l).1, (choose_le_two_mul_mid hh l).2]
    · rw [Nat.card_Icc, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  let z (p : (_ : Word h) × Finset (Fin h)) : Word h :=
    fun i => if i ∈ determined k M R p.1 then decide (i ∈ p.2) else p.1 i
  have hz (p : (_ : Word h) × Finset (Fin h)) (i : Fin h) (hi : R i = false) :
      z p i = p.1 i := ite_eq_right fun h' => by simp [(mem_determined.mp h').1] at hi
  rw [Finset.sum_congr rfl fun x _ => (Finset.card_powerset (determined k M R x)).symm,
    ← Finset.card_sigma]
  refine (Finset.card_le_card_of_injOn (fun p => (M p.1, z p)) (t := Finset.univ ×ˢ near)
    ?_ ?_).trans ?_
  · intro p hp
    have hp' : weight p.1 = k := mem_layer.mp (Finset.mem_sigma.mp hp).1
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨weight (z p), Finset.mem_Icc.mpr ?_, mem_layer.mpr rfl⟩⟩
    have h₁ := weight_le_add (hz p)
    have h₂ := weight_le_add (x := z p) (z := p.1) fun i hi => (hz p i hi).symm
    omega
  · rintro ⟨x, w⟩ hp ⟨x', w'⟩ hp' heq
    rw [Finset.mem_coe, Finset.mem_sigma, mem_layer, Finset.mem_powerset] at hp hp'
    obtain ⟨hM, hzz⟩ := Prod.mk.inj heq
    have hsame : SameFibre k M R x x' := ⟨hp'.1, hM.symm, fun i hi =>
      (hz ⟨x', w'⟩ i hi).symm.trans ((congrFun hzz i).symm.trans (hz ⟨x, w⟩ i hi))⟩
    have hD := determined_eq hp.1 hsame
    have hx : x' = x := funext fun i => by
      by_cases hi : i ∈ determined k M R x
      · exact (mem_determined.mp hi).2 x' hsame
      · have := congrFun hzz i
        simp only [z, hD, hi, ite_false] at this
        exact this.symm
    subst hx
    have hw : w = w' := by
      ext i
      by_cases hi : i ∈ determined k M R x'
      · have := congrFun hzz i
        simp only [z, hi, ite_true, decide_eq_decide] at this
        exact this
      · exact iff_of_false (fun h' => hi (hp.2 h')) fun h' => hi (hp'.2 h')
    rw [hw]
  · rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_left _ hnear

/-- The mean of `F_R` over the layer is at most `log (2 |Code| (2|R| + 1))`. -/
theorem sum_card_determined_le [Fintype Code] [Nonempty Code] (hh : 1 ≤ h)
    (hk : k = mid h ∨ k = mid h - 1) (M : Word h → Code) (R : Word h) :
    log 2 * ∑ x ∈ layer h k, ((determined k M R x).card : ℝ) ≤
      h.choose k * (log (2 * Fintype.card Code) + log (2 * weight R + 1)) := by
  have hcode : (0 : ℝ) < Fintype.card Code := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (0 : ℝ) < 2 * weight R + 1 := by positivity
  set P : ℝ := 2 * Fintype.card Code * (2 * weight R + 1) with hP
  have hP₀ : 0 < P := by positivity
  have hcount : ∑ x ∈ layer h k, (2 : ℝ) ^ (determined k M R x).card ≤ P * h.choose k := by
    have := sum_two_pow_determined_le hh hk M R
    calc ∑ x ∈ layer h k, (2 : ℝ) ^ (determined k M R x).card
        = ((∑ x ∈ layer h k, 2 ^ (determined k M R x).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((Fintype.card Code * ((2 * weight R + 1) * (2 * h.choose k)) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = P * h.choose k := by rw [hP]; push_cast; ring
  have hterm (x : Word h) : log 2 * (determined k M R x).card ≤
      log P + (2 ^ (determined k M R x).card / P - 1) := by
    have := log_le_sub_one_of_pos (show 0 < (2 : ℝ) ^ (determined k M R x).card / P by positivity)
    rw [log_div (by positivity) hP₀.ne', log_pow] at this
    linarith
  rw [← log_mul (by positivity) hd.ne', ← hP, Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, card_layer, nsmul_eq_mul, mul_one]
  have : (∑ x ∈ layer h k, (2 : ℝ) ^ (determined k M R x).card) / P ≤ h.choose k := by
    rw [div_le_iff₀ hP₀, mul_comm]
    exact hcount
  linarith

end Determined

/-! ### Edges with a drop -/

/-- "Orient an edge by the layer means." The middle layer of larger mean has weight `k`, and
flipping a coordinate with value `β` moves to the other one. -/
theorem exists_orientation {h : ℕ} {G : Word h → ℝ} {lam : ℝ} (h₀ : 0 < lam)
    (hgap : lam ≤ layerGap G) : 1 ≤ h ∧ ∃ (β : Bool) (k : ℕ), (k = mid h ∨ k = mid h - 1) ∧
      h ≤ 2 * degree h k β ∧ lam * (h.choose k * degree h k β) ≤
        ∑ x ∈ layer h k, ∑ j with x j = β, (G x - G (Function.update x j !β)) := by
  have hh : 1 ≤ h := by
    by_contra hh
    obtain rfl : h = 0 := by omega
    rw [layerGap, show mid 0 - 1 = mid 0 from rfl, sub_self, abs_zero] at hgap
    linarith
  have hm : 1 ≤ mid h ∧ h ≤ 2 * mid h ∧ 2 * mid h ≤ h + 1 := by unfold mid; omega
  have key (β : Bool) (k : ℕ) (hk : k ≤ h)
      (hmean : lam ≤ layerMean k G - layerMean (neighbour k β) G) :
      lam * (h.choose k * degree h k β) ≤
        ∑ x ∈ layer h k, ∑ j with x j = β, (G x - G (Function.update x j !β)) := by
    have h₁ : ∑ x ∈ layer h k, ∑ j with x j = β, G x =
        h.choose k * degree h k β * layerMean k G := by
      rw [mul_right_comm, ← sum_layer hk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_const, card_filter_eq, mem_layer.mp hx, nsmul_eq_mul, mul_comm]
    simp only [Finset.sum_sub_distrib]
    rw [h₁, sum_flip, ← mul_sub, mul_comm]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  refine ⟨hh, ?_⟩
  rcases abs_cases (layerMean (mid h) G - layerMean (mid h - 1) G) with ⟨heq, -⟩ | ⟨heq, -⟩
  · refine ⟨true, mid h, .inl rfl, hm.2.1, key true _ mid_le ?_⟩
    exact hgap.trans_eq heq
  · refine ⟨false, mid h - 1, .inr rfl, by simp only [degree, Bool.false_eq_true, ite_false]; omega,
      key false _ ((Nat.sub_le _ _).trans mid_le) ?_⟩
    rw [layerGap, heq, neg_sub] at hgap
    simpa [neighbour, Nat.sub_add_cancel hm.1] using hgap

/-! ### Lemma 3.6 -/

section Counting

variable {h : ℕ} {A C : Type*} [Finite A] [Finite C] [Nonempty A] [Nonempty C]
  {W : Word h → A → C → ℝ} {Code : Type*} {k : ℕ}

omit [Finite A] [Finite C] [Nonempty A] [Nonempty C] in
/-- "Determine a hidden coordinate." Across an edge `(x,y)` with a drop of at least `4η`, the
flipped coordinate is determined if it is hidden and few certificates at `y` meet the other hidden
coordinates. -/
theorem mem_determined_of_drop (hW₀ : ∀ x a c, 0 ≤ W x a c) (hW₁ : ∀ x a c, W x a c ≤ 1) {η : ℝ}
    (hη : 0 < η) {s : ℕ} (hs : 0 < s) {rows : Word h → Fin s → A}
    (hrows : ∀ x c, matrixValue (W x) - η ≤ (∑ i, W x (rows x i) c) / s) {M : Word h → Code}
    (hM : ∀ x x', M x' = M x → rows x' = rows x ∧ matrixValue (W x) - η ≤ matrixValue (W x'))
    {x y : Word h} {j : Fin h} (hxy : y = Function.update x j !(x j))
    (hdrop : 4 * η ≤ matrixValue (W x) - matrixValue (W y)) {c : C}
    (hc : (∑ i, W y (rows x i) c) / s ≤ matrixValue (W y)) {S : Fin s → Finset (Fin h)}
    (hS : ∀ i, IsUpperCertificate (fun z => W z (rows x i) c) y (S i)) {R : Word h}
    (hj : R j = true) (hfew : ∑ i, ∑ l ∈ (S i).erase j, bit (R l) ≤ η * s) :
    j ∈ determined k M R x := by
  refine mem_determined.mpr ⟨hj, fun x' hx' => ?_⟩
  by_contra hne
  have hbit (l : Fin h) : 0 ≤ bit (R l) := by cases R l <;> simp
  have hentry (i : Fin s) :
      W x' (rows x i) c ≤ W y (rows x i) c + ∑ l ∈ (S i).erase j, bit (R l) := by
    by_cases hl : ∃ l ∈ (S i).erase j, R l = true
    · obtain ⟨l, hl, hRl⟩ := hl
      have := Finset.single_le_sum (f := fun l => bit (R l)) (fun l _ => hbit l) hl
      simp only [hRl, bit_true] at this
      linarith [hW₁ x' (rows x i) c, hW₀ y (rows x i) c]
    · push Not at hl
      refine (hS i x' fun l hl' => ?_).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hbit l))
      by_cases hlj : l = j
      · subst hlj
        rw [hxy, Function.update_self]
        cases h₁ : x l <;> cases h₂ : x' l <;> simp_all
      · rw [hxy, Function.update_of_ne hlj]
        exact hx'.2.2 l (by simpa using hl l (Finset.mem_erase.mpr ⟨hlj, hl'⟩))
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsum : (∑ i, W x' (rows x i) c) / s ≤ (∑ i, W y (rows x i) c) / s + η := by
    rw [div_add' _ _ _ hs'.ne']
    refine div_le_div_of_nonneg_right ?_ hs'.le
    refine (Finset.sum_le_sum fun i _ => hentry i).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add_right hfew _
  obtain ⟨h₁, h₂⟩ := hM x x' hx'.2.1
  have h₃ := hrows x' c
  rw [h₁] at h₃
  linarith

/-- The hidden set: "hiding each coordinate independently with probability `p`". -/
noncomputable def hiddenSet (h : ℕ) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : PMF (Word h) :=
  independent fun _ => coin p h₀ h₁

theorem expect_hiding {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (j : Fin h) :
    expect (hiddenSet h p h₀ h₁) (fun R => bit (R j)) = p := by
  refine (expect_independent_eval (fun _ : Fin h => coin p h₀ h₁) j bit).trans ?_
  rw [expect_coin]
  simp

theorem expect_hiding_mul {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {j l : Fin h} (hjl : j ≠ l) :
    expect (hiddenSet h p h₀ h₁) (fun R => bit (R j) * bit (R l)) = p * p := by
  refine (expect_independent_mul (fun _ : Fin h => coin p h₀ h₁) hjl bit bit).trans ?_
  rw [expect_coin]
  simp

theorem expect_weight_hiding {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    expect (hiddenSet h p h₀ h₁) (fun R => (weight R : ℝ)) = h * p := by
  simp only [cast_weight, expect_finset_sum, expect_hiding]
  simp

open Classical in
/-- The chance that the flipped coordinate is hidden and determined is at least `p − vp²/η`, by
Markov's inequality. -/
theorem le_expect_determined (hW₀ : ∀ x a c, 0 ≤ W x a c) (hW₁ : ∀ x a c, W x a c ≤ 1) {η : ℝ}
    (hη : 0 < η) {s : ℕ} (hs : 0 < s) {rows : Word h → Fin s → A}
    (hrows : ∀ x c, matrixValue (W x) - η ≤ (∑ i, W x (rows x i) c) / s) {M : Word h → Code}
    (hM : ∀ x x', M x' = M x → rows x' = rows x ∧ matrixValue (W x) - η ≤ matrixValue (W x'))
    {v : ℕ} (hcert : ∀ a c y, ∃ S, IsUpperCertificate (fun x => W x a c) y S ∧ S.card ≤ v)
    {x y : Word h} {j : Fin h} (hxy : y = Function.update x j !(x j))
    (hdrop : 4 * η ≤ matrixValue (W x) - matrixValue (W y)) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    p - v * p ^ 2 / η ≤ expect (hiddenSet h p h₀ h₁) fun R =>
      if j ∈ determined k M R x then 1 else 0 := by
  obtain ⟨c, hc⟩ := exists_column_le hs (W y) (rows x)
  choose S hS hcard using fun i => hcert (rows x i) c y
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hbit (R : Word h) (l : Fin h) : 0 ≤ bit (R l) := by cases R l <;> simp
  have hpoint (R : Word h) : bit (R j) - (η * s)⁻¹ *
      (∑ i, ∑ l ∈ (S i).erase j, bit (R j) * bit (R l)) ≤
        if j ∈ determined k M R x then 1 else 0 := by
    cases hj : R j
    · simp only [bit_false, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
      split_ifs <;> norm_num
    · simp only [bit_true, one_mul]
      have hnn : 0 ≤ ∑ i, ∑ l ∈ (S i).erase j, bit (R l) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hbit R l
      by_cases hfew : ∑ i, ∑ l ∈ (S i).erase j, bit (R l) ≤ η * s
      · rw [ite_eq_left (mem_determined_of_drop hW₀ hW₁ hη hs hrows hM hxy hdrop hc hS hj hfew)]
        have : 0 ≤ (η * s)⁻¹ * ∑ i, ∑ l ∈ (S i).erase j, bit (R l) := by positivity
        linarith
      · have : 1 < (η * s)⁻¹ * ∑ i, ∑ l ∈ (S i).erase j, bit (R l) := by
          rw [← div_eq_inv_mul, one_lt_div (by positivity)]
          exact lt_of_not_ge hfew
        split_ifs <;> linarith
  refine le_trans ?_ (expect_mono _ hpoint)
  rw [expect_sub, expect_const_mul, expect_hiding]
  simp only [expect_finset_sum]
  have hsum : ∑ i, ∑ l ∈ (S i).erase j,
      expect (hiddenSet h p h₀ h₁) (fun R => bit (R j) * bit (R l)) ≤ s * (v * p ^ 2) := by
    calc _ ≤ ∑ _i : Fin s, (v * p ^ 2 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Finset.sum_congr rfl fun l hl =>
            expect_hiding_mul h₀ h₁ (Finset.ne_of_mem_erase hl).symm, Finset.sum_const,
            nsmul_eq_mul, ← sq]
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (sq_nonneg p)
          exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (hcard i)
      _ = _ := by simp
  have : (η * s)⁻¹ * (s * (v * p ^ 2)) = v * p ^ 2 / η := by field_simp
  linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ (η * s)⁻¹ by positivity)]

end Counting

/-- The constant in Lemma 3.6. -/
noncomputable def countConstant (lam : ℝ) : ℝ :=
  256 / (lam ^ 2 * log 2) *
    (log 2 * (64 / lam ^ 2 + 2) + log (8 / lam + 1) + log (32 / (lam * log 2)))

theorem countConstant_pos {lam : ℝ} (h₀ : 0 < lam) (h₁ : lam ≤ 1) : 0 < countConstant lam := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlog₁ : log 2 < 1 := by linarith [log_two_lt_d9]
  have h₂ : 0 ≤ log (8 / lam + 1) := log_nonneg (by linarith [show 0 < 8 / lam by positivity])
  have h₃ : 0 ≤ log (32 / (lam * log 2)) := by
    refine log_nonneg ?_
    rw [one_le_div (by positivity)]
    nlinarith
  unfold countConstant
  positivity

/-- **Lemma 3.6** (counting determined coordinates). Let `G(x) = val W(x)` on `{0,1}^h`, where `W`
has entries in `[0,1]` and at most `2^b` rows and `2^b` columns, `b ≥ 1`. Suppose that every entry
has an upper certificate of size at most `v` at every input, `v ≥ 1`. If `D_h(G) ≥ λ` then
`h = O_λ(v b²)`. -/
theorem counting_determined_coordinates {lam : ℝ} (hl₀ : 0 < lam) (hl₁ : lam ≤ 1) {h b v : ℕ}
    (hb : 1 ≤ b) (hv : 1 ≤ v) {A C : Type*} [Finite A] [Nonempty A] [Finite C] [Nonempty C]
    (hA : Nat.card A ≤ 2 ^ b) (hC : Nat.card C ≤ 2 ^ b) {W : Word h → A → C → ℝ}
    (hW₀ : ∀ x a c, 0 ≤ W x a c) (hW₁ : ∀ x a c, W x a c ≤ 1)
    (hcert : ∀ a c y, ∃ S, IsUpperCertificate (fun x => W x a c) y S ∧ S.card ≤ v)
    (hgap : lam ≤ layerGap fun x => matrixValue (W x)) :
    (h : ℝ) ≤ countConstant lam * v * b ^ 2 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨hh, β, k, hk, hdeg, hdrop⟩ := exists_orientation hl₀ hgap
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlog₁ : log 2 < 1 := by linarith [log_two_lt_d9]
  have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hv' : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv
  -- "Encode the list and its guaranteed payoff."
  set G : Word h → ℝ := fun x => matrixValue (W x) with hG
  have hG₀ (x) : 0 ≤ G x := matrixValue_nonneg (hW₀ x)
  have hG₁ (x) : G x ≤ 1 := matrixValue_le_one (hW₁ x)
  obtain ⟨η, hηdef⟩ : ∃ η, η = lam / 8 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  set s := listLength (b - 1) η with hs
  have hs₀ : 0 < s := listLength_pos _ hη
  choose rows hrows using fun x =>
    exists_rows (hW₀ x) (hW₁ x) (B := b - 1) (by rwa [Nat.sub_add_cancel hb]) hη
  let M (x : Word h) : (Fin s → A) × Fin (⌊1 / η⌋₊ + 1) :=
    (rows x, ⟨⌊G x / η⌋₊, Nat.lt_succ_of_le
      (Nat.floor_le_floor (div_le_div_of_nonneg_right (hG₁ x) hη.le))⟩)
  have hM (x x') (hxx : M x' = M x) :
      rows x' = rows x ∧ matrixValue (W x) - η ≤ matrixValue (W x') := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxx
    refine ⟨h₁, ?_⟩
    have h₃ : ⌊G x' / η⌋₊ = ⌊G x / η⌋₊ := Fin.mk.inj h₂
    have h₄ := Nat.floor_le (div_nonneg (hG₀ x') hη.le)
    have h₅ := Nat.lt_floor_add_one (G x / η)
    rw [← h₃, div_lt_iff₀ hη] at h₅
    rw [le_div_iff₀ hη] at h₄
    change G x - η ≤ G x'
    linarith
  -- The hidden set.
  obtain ⟨p, hpdef⟩ : ∃ p, p = η / (2 * v) := ⟨_, rfl⟩
  have hp₀ : 0 < p := by rw [hpdef]; positivity
  have hp₁ : p ≤ 1 := by
    rw [hpdef, div_le_one (by positivity)]
    linarith
  have hedge (x : Word h) (j : Fin h) (hj : x j = β) :
      p / 2 * (G x - G (Function.update x j !β) - 4 * η) ≤
        expect (hiddenSet h p hp₀.le hp₁) fun R => if j ∈ determined k M R x then 1 else 0 := by
    by_cases hd : 4 * η ≤ G x - G (Function.update x j !β)
    · refine le_trans ?_ (le_expect_determined hW₀ hW₁ hη hs₀ hrows hM hcert (by rw [hj]) hd
        hp₀.le hp₁)
      have : v * p ^ 2 / η = p / 2 := by
        rw [hpdef]
        field_simp
      rw [this]
      nlinarith [hG₁ x, hG₀ (Function.update x j !β)]
    · refine le_trans ?_ (expect_nonneg _ fun R => by split_ifs <;> norm_num)
      nlinarith
  have hlower : h.choose k * (p * lam * h / 8) ≤ expect (hiddenSet h p hp₀.le hp₁) fun R =>
      ∑ x ∈ layer h k, ((determined k M R x).card : ℝ) := by
    have h₁ : ∑ x ∈ layer h k, ∑ j with x j = β,
        p / 2 * (G x - G (Function.update x j !β) - 4 * η) ≤
          expect (hiddenSet h p hp₀.le hp₁) fun R =>
            ∑ x ∈ layer h k, ((determined k M R x).card : ℝ) := by
      rw [expect_finset_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (Finset.sum_le_sum fun j hj => hedge x j (Finset.mem_filter.mp hj).2).trans ?_
      rw [← expect_finset_sum]
      refine expect_mono _ fun R => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2)
    refine le_trans ?_ h₁
    have h₂ : ∑ x ∈ layer h k, ∑ j with x j = β, 4 * η =
        h.choose k * degree h k β * (4 * η) := by
      rw [Finset.sum_congr rfl fun x hx => by
        rw [Finset.sum_const, card_filter_eq, mem_layer.mp hx, nsmul_eq_mul], Finset.sum_const,
        card_layer, nsmul_eq_mul, mul_assoc]
    simp only [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib] at hdrop h₂ ⊢
    rw [h₂]
    have hdeg' : (h : ℝ) ≤ 2 * degree h k β := by exact_mod_cast hdeg
    have hc : (0 : ℝ) ≤ h.choose k := Nat.cast_nonneg _
    have h₃ : lam / 2 * (h.choose k * degree h k β) ≤
        ∑ x ∈ layer h k, ∑ j with x j = β, G x -
          ∑ x ∈ layer h k, ∑ j with x j = β, G (Function.update x j !β) -
            h.choose k * degree h k β * (4 * η) := by
      rw [hηdef]
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ (half_pos hp₀).le
    refine le_trans ?_ h₄
    have : h.choose k * (p * lam * h / 8) ≤
        h.choose k * (p * lam * (2 * degree h k β) / 8) := by gcongr
    refine this.trans (le_of_eq ?_)
    ring
  -- "Count the fibres."
  obtain ⟨α, hα⟩ : ∃ α, α = lam * log 2 / 32 := ⟨_, rfl⟩
  have hα₀ : 0 < α := by rw [hα]; positivity
  have hα₁ : α ≤ 1 := by rw [hα]; nlinarith
  have hupper : log 2 * expect (hiddenSet h p hp₀.le hp₁)
      (fun R => ∑ x ∈ layer h k, ((determined k M R x).card : ℝ)) ≤
        h.choose k * (log (2 * Fintype.card ((Fin s → A) × Fin (⌊1 / η⌋₊ + 1))) +
          (2 * α * (h * p) - log α)) := by
    rw [← expect_const_mul]
    refine (expect_mono _ fun R => (sum_card_determined_le hh hk M R).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (b := log (2 * (weight R : ℝ) + 1))
        (c := 2 * α * weight R - log α) ?_ _) (Nat.cast_nonneg _))).trans (le_of_eq ?_)
    · have hd : (0 : ℝ) < 2 * weight R + 1 := by positivity
      have := log_le_sub_one_of_pos (mul_pos hα₀ hd)
      rw [log_mul hα₀.ne' hd.ne'] at this
      linarith
    · rw [expect_const_mul]
      congr 1
      rw [show (fun R : Word h => log (2 * Fintype.card ((Fin s → A) × Fin (⌊1 / η⌋₊ + 1))) +
        (2 * α * weight R - log α)) = fun R : Word h => 2 * α * weight R +
          (log (2 * Fintype.card ((Fin s → A) × Fin (⌊1 / η⌋₊ + 1))) - log α) from
            funext fun R => by ring, expect_add, expect_const_mul, expect_weight_hiding,
        expect_const]
      ring
  have hchoose : (0 : ℝ) < h.choose k := Nat.cast_pos.mpr (Nat.choose_pos (by
    rcases hk with rfl | rfl
    exacts [mid_le, (Nat.sub_le _ _).trans mid_le]))
  have hmain : log 2 * (p * lam * h / 8) ≤
      log (2 * Fintype.card ((Fin s → A) × Fin (⌊1 / η⌋₊ + 1))) + (2 * α * (h * p) - log α) := by
    refine le_of_mul_le_mul_left ?_ hchoose
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hlower hlog.le).trans hupper)
    ring
  -- The size of the code.
  have hcode : log (2 * Fintype.card ((Fin s → A) × Fin (⌊1 / η⌋₊ + 1))) ≤
      log 2 + s * (b * log 2) + log (8 / lam + 1) := by
    have hcA : (Fintype.card A : ℝ) ≤ 2 ^ b := by
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast hA
    have hcA₀ : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [log_mul two_ne_zero (by positivity), log_mul (by positivity) (by positivity), log_pow,
      add_assoc]
    refine add_le_add_right (add_le_add ?_ (log_le_log (by positivity) ?_)) _
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← log_pow]
      exact log_le_log hcA₀ hcA
    · refine add_le_add_left ((Nat.floor_le (by positivity)).trans_eq ?_) _
      rw [hηdef]
      field_simp
  have hslen : (s : ℝ) ≤ b * (64 / lam ^ 2 + 1) := by
    have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ (((b - 1 : ℕ) + 1) * log 2 + 1) / (2 * η ^ 2) by
      positivity)).le
    have h₂ : (((b - 1 : ℕ) : ℝ) + 1) = b := by
      rw [Nat.cast_sub hb]
      push_cast
      ring
    rw [h₂] at h₁
    refine (le_of_eq_of_le (by rw [hs, listLength, h₂]) h₁).trans ?_
    have h₃ : (b * log 2 + 1) / (2 * η ^ 2) ≤ 2 * b / (2 * η ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h₄ : 2 * b / (2 * η ^ 2) = b * (64 / lam ^ 2) := by
      rw [hηdef]
      field_simp
      norm_num
    rw [h₄] at h₃
    linarith
  have hlogα : -log α = log (32 / (lam * log 2)) := by
    rw [hα, ← log_inv, inv_div]
  -- Solve for `h`.
  have hL₁ : 0 ≤ log (8 / lam + 1) := log_nonneg (by linarith [show 0 < 8 / lam by positivity])
  have hL₂ : 0 ≤ log (32 / (lam * log 2)) := by
    refine log_nonneg ?_
    rw [one_le_div (by positivity)]
    nlinarith
  have hb₂ : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ hb'
  have hsb : s * (b * log 2) ≤ b ^ 2 * ((64 / lam ^ 2 + 1) * log 2) :=
    (mul_le_mul_of_nonneg_right hslen (by positivity)).trans_eq (by ring)
  have hfinal : lam ^ 2 * log 2 / (256 * v) * h ≤
      b ^ 2 * (log 2 * (64 / lam ^ 2 + 2) + log (8 / lam + 1) + log (32 / (lam * log 2))) := by
    have h₁ : log 2 * (p * lam * h / 8) - 2 * α * (h * p) = lam ^ 2 * log 2 / (256 * v) * h := by
      rw [hα, hpdef, hηdef]
      field_simp
      ring
    rw [← h₁]
    have h₂ := mul_le_mul_of_nonneg_right hb₂ hlog.le
    have h₃ := mul_le_mul_of_nonneg_right hb₂ hL₁
    have h₄ := mul_le_mul_of_nonneg_right hb₂ hL₂
    nlinarith
  rw [countConstant]
  calc (h : ℝ) = 256 * v / (lam ^ 2 * log 2) * (lam ^ 2 * log 2 / (256 * v) * h) := by
        field_simp
    _ ≤ 256 * v / (lam ^ 2 * log 2) * (b ^ 2 * (log 2 * (64 / lam ^ 2 + 2) +
          log (8 / lam + 1) + log (32 / (lam * log 2)))) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

end TrulyConcurrentDebate
