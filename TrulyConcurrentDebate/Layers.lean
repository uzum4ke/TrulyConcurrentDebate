module

public import TrulyConcurrentDebate.Independent
public import TrulyConcurrentDebate.Tasks
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Logic.Equiv.Fintype

/-!
# Hamming layers

The layers of the cube, the layer gap `D_n` at the start of §3, and the permutation argument that
the paper calls "by permutation invariance": a sum over a family of words that is closed under
permuting coordinates, and lies in one layer, is a multiple of the mean over that layer.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {n : ℕ}

/-- "A layer of weight `t` consists of the words of weight `t`." -/
def layer (n k : ℕ) : Finset (Word n) := Finset.univ.filter fun z => weight z = k

@[simp] theorem mem_layer {k : ℕ} {z : Word n} : z ∈ layer n k ↔ weight z = k := by simp [layer]

theorem weight_eq_card (z : Word n) : weight z = (Finset.univ.filter fun j => z j = true).card := by
  rw [weight, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => by cases z j <;> rfl

theorem card_layer (n k : ℕ) : (layer n k).card = n.choose k := by
  rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  refine Finset.card_nbij' (fun z => Finset.univ.filter fun j => z j = true) ofFinset ?_ ?_ ?_ ?_
  · intro z hz
    simpa [← weight_eq_card] using hz
  · intro s hs
    simpa using hs
  · intro z _
    funext j
    cases h : z j <;> simp [ofFinset, h]
  · intro s _
    ext j
    simp [ofFinset]

theorem layer_nonempty {k : ℕ} (h : k ≤ n) : (layer n k).Nonempty := by
  rw [← Finset.card_pos, card_layer]
  exact Nat.choose_pos h

theorem sum_layers (G : Word n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), ∑ z ∈ layer n k, G z = ∑ z, G z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := Finset.range (n + 1))
    fun z _ => Finset.mem_range_succ_iff.mpr (weight_le z)]
  rfl

/-- A function of the weight, summed over all words. -/
theorem sum_word_eq {m : ℕ} (F : ℕ → ℝ) :
    ∑ z : Word m, F (weight z) = ∑ s ∈ Finset.range (m + 1), m.choose s * F s := by
  rw [← sum_layers]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun z hz => by rw [mem_layer.mp hz], Finset.sum_const, card_layer,
    nsmul_eq_mul]

/-- `𝔼_{|z| = k} G(z)`, the uniform expectation over a layer. -/
noncomputable def layerMean (k : ℕ) (G : Word n → ℝ) : ℝ := (∑ z ∈ layer n k, G z) / n.choose k

/-- The weight `⌈n/2⌉` of the upper middle layer. The other middle layer has weight one less. -/
def mid (n : ℕ) : ℕ := (n + 1) / 2

/-- The layer gap `D_n(G) = |𝔼_{|z| = t} G(z) − 𝔼_{|z| = t−1} G(z)|`, where `t = ⌈n/2⌉`. -/
noncomputable def layerGap (G : Word n → ℝ) : ℝ :=
  |layerMean (mid n) G - layerMean (mid n - 1) G|

theorem sum_layer {k : ℕ} (h : k ≤ n) (G : Word n → ℝ) :
    ∑ z ∈ layer n k, G z = n.choose k * layerMean k G := by
  rw [layerMean, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'

theorem layerMean_const {k : ℕ} (h : k ≤ n) (c : ℝ) : layerMean k (fun _ : Word n => c) = c := by
  rw [layerMean, Finset.sum_const, card_layer, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'

theorem layerMean_congr {k : ℕ} {G G' : Word n → ℝ} (h : ∀ z, weight z = k → G z = G' z) :
    layerMean k G = layerMean k G' := by
  rw [layerMean, layerMean, Finset.sum_congr rfl fun z hz => h z (mem_layer.mp hz)]

theorem layerMean_mono {k : ℕ} {G G' : Word n → ℝ} (h : ∀ z, weight z = k → G z ≤ G' z) :
    layerMean k G ≤ layerMean k G' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz => h z (mem_layer.mp hz))
    (Nat.cast_nonneg _)

theorem layerMean_sub (k : ℕ) (G G' : Word n → ℝ) :
    layerMean k (fun z => G z - G' z) = layerMean k G - layerMean k G' := by
  rw [layerMean, Finset.sum_sub_distrib, sub_div, layerMean, layerMean]

theorem layerMean_expect {Ω : Type*} [Finite Ω] (law : PMF Ω) (k : ℕ) (G : Ω → Word n → ℝ) :
    layerMean k (fun z => expect law fun ω => G ω z) = expect law fun ω => layerMean k (G ω) := by
  simp only [layerMean, div_eq_inv_mul, expect_const_mul, ← expect_finset_sum]

theorem layerMean_nonneg {k : ℕ} {G : Word n → ℝ} (h : ∀ z, 0 ≤ G z) : 0 ≤ layerMean k G :=
  div_nonneg (Finset.sum_nonneg fun z _ => h z) (Nat.cast_nonneg _)

theorem layerMean_le_one {k : ℕ} {G : Word n → ℝ} (h : ∀ z, G z ≤ 1) : layerMean k G ≤ 1 := by
  rw [layerMean, ← card_layer]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  simpa using Finset.sum_le_card_nsmul (layer n k) G 1 fun z _ => h z

theorem layerMean_mem_of_close {k : ℕ} (hk : k ≤ n) {G G' : Word n → ℝ} {δ : ℝ}
    (h : ∀ z, |G z - G' z| ≤ δ) : |layerMean k G - layerMean k G'| ≤ δ := by
  rw [← layerMean_sub, abs_le]
  constructor
  · rw [← layerMean_const hk (-δ)]
    exact layerMean_mono fun z _ => (abs_le.mp (h z)).1
  · rw [← layerMean_const hk δ]
    exact layerMean_mono fun z _ => (abs_le.mp (h z)).2

theorem mid_le : mid n ≤ n := by unfold mid; omega

/-- Moving a function by at most `δ` pointwise changes the layer gap by at most `2δ`. -/
theorem layerGap_le_add {G G' : Word n → ℝ} {δ : ℝ} (h : ∀ z, |G z - G' z| ≤ δ) :
    layerGap G ≤ layerGap G' + 2 * δ := by
  have h₁ := abs_le.mp (layerMean_mem_of_close (k := mid n) mid_le h)
  have h₂ := abs_le.mp (layerMean_mem_of_close (k := mid n - 1) ((Nat.sub_le _ _).trans mid_le) h)
  have h₃ := neg_abs_le (layerMean (mid n) G' - layerMean (mid n - 1) G')
  have h₄ := le_abs_self (layerMean (mid n) G' - layerMean (mid n - 1) G')
  rw [layerGap, layerGap, abs_le]
  constructor <;> linarith

theorem layerGap_le_one {G : Word n → ℝ} (h₀ : ∀ z, 0 ≤ G z) (h₁ : ∀ z, G z ≤ 1) :
    layerGap G ≤ 1 := by
  rw [layerGap, abs_le]
  constructor <;> linarith [layerMean_nonneg (k := mid n) h₀, layerMean_nonneg (k := mid n - 1) h₀,
    layerMean_le_one (k := mid n) h₁, layerMean_le_one (k := mid n - 1) h₁]

theorem layerGap_one_sub (G : Word n → ℝ) :
    layerGap (fun z => 1 - G z) = layerGap G := by
  have : mid n - 1 ≤ n := (Nat.sub_le _ _).trans mid_le
  rw [layerGap, layerMean_sub, layerMean_sub, layerMean_const mid_le, layerMean_const this,
    layerGap, abs_sub_comm]
  congr 1
  ring

/-! ### Permuting coordinates -/

theorem weight_comp_perm (z : Word n) (π : Equiv.Perm (Fin n)) : weight (z ∘ π) = weight z :=
  Equiv.sum_comp π fun j => (z j).toNat

/-- Two words of the same weight differ by a permutation of the coordinates. -/
theorem exists_perm_of_weight_eq {x y : Word n} (h : weight x = weight y) :
    ∃ π : Equiv.Perm (Fin n), x ∘ π = y := by
  classical
  have hcard : Fintype.card {j // y j = true} = Fintype.card {j // x j = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← weight_eq_card, ← weight_eq_card, h]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, funext fun j => ?_⟩
  by_cases hj : y j = true
  · rw [hj]
    exact e.extendSubtype_mem j hj
  · rw [Bool.not_eq_true] at hj
    rw [hj]
    exact Bool.not_eq_true _ ▸ e.extendSubtype_not_mem j (by simp [hj])

theorem layerMean_comp_perm (k : ℕ) (G : Word n → ℝ) (π : Equiv.Perm (Fin n)) :
    layerMean k (fun z => G (z ∘ π)) = layerMean k G := by
  rw [layerMean, layerMean]
  congr 1
  refine Finset.sum_bijective (fun z => z ∘ π) (π.arrowCongr (Equiv.refl Bool)).symm.bijective ?_
    fun _ _ => rfl
  intro z
  rw [mem_layer, mem_layer, weight_comp_perm]

/-- "By permutation invariance." A uniform permutation makes the image of any word uniform on its
layer. -/
theorem expect_perm (G : Word n → ℝ) (z : Word n) :
    expect (uniform (Equiv.Perm (Fin n))) (fun π => G (z ∘ π)) = layerMean (weight z) G := by
  have hconst (x : Word n) (hx : weight x = weight z) :
      expect (uniform (Equiv.Perm (Fin n))) (fun π => G (x ∘ π)) =
        expect (uniform (Equiv.Perm (Fin n))) fun π => G (z ∘ π) := by
    obtain ⟨ρ, rfl⟩ := exists_perm_of_weight_eq hx.symm
    exact expect_uniform_equiv (Equiv.mulLeft ρ) fun π => G (z ∘ π)
  rw [← layerMean_const (weight_le z) (expect (uniform (Equiv.Perm (Fin n))) fun π => G (z ∘ π)),
    ← layerMean_congr hconst, layerMean_expect]
  simp only [layerMean_comp_perm, expect_const]

/-- A weighted family of words that is closed under permuting coordinates and lies in the layer of
weight `k` averages to the mean of that layer. -/
theorem sum_eq_of_invariant {I : Type*} [Fintype I] (w : I → Word n) (c : I → ℝ)
    (act : Equiv.Perm (Fin n) → I ≃ I) (hw : ∀ π i, w (act π i) = w i ∘ π)
    (hc : ∀ π i, c (act π i) = c i) {k : ℕ} (hk : ∀ i, c i ≠ 0 → weight (w i) = k)
    (G : Word n → ℝ) : ∑ i, c i * G (w i) = (∑ i, c i) * layerMean k G := by
  have h (π : Equiv.Perm (Fin n)) : ∑ i, c i * G (w i) = ∑ i, c i * G (w i ∘ π) := by
    rw [← (act π).sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [hw, hc]
  rw [← expect_const (uniform (Equiv.Perm (Fin n))) (∑ i, c i * G (w i)),
    congrArg (expect _) (funext h), expect_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expect_const_mul, expect_perm]
  by_cases hi : c i = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [hk i hi]

/-! ### Edges between neighbouring layers -/

/-- The number of coordinates whose flip takes a word of weight `k` in the direction `!β`. -/
def degree (n k : ℕ) (β : Bool) : ℕ := if β then k else n - k

/-- The weight of the layer reached from weight `k` by changing a coordinate `β` to `!β`. -/
def neighbour (k : ℕ) (β : Bool) : ℕ := if β then k - 1 else k + 1

theorem card_filter_eq (z : Word n) (β : Bool) :
    (Finset.univ.filter fun j => z j = β).card = degree n (weight z) β := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun j => z j = true
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' := weight_eq_card z
  cases β
  · simp only [degree, Bool.not_eq_true] at h ⊢
    simp only [Bool.false_eq_true, ite_false]
    omega
  · simp only [degree, ite_true]
    omega

theorem weight_flip {z : Word n} {j : Fin n} {β : Bool} (h : z j = β) :
    weight (Function.update z j !β) = neighbour (weight z) β := by
  have := weight_update z j !β
  rw [h] at this
  cases β <;> simp [neighbour] at this ⊢ <;> omega

/-- The other end of a uniform edge from a layer is uniform on the neighbouring layer. -/
theorem sum_flip (k : ℕ) (β : Bool) (G : Word n → ℝ) :
    ∑ x ∈ layer n k, ∑ j with x j = β, G (Function.update x j !β) =
      n.choose k * degree n k β * layerMean (neighbour k β) G := by
  classical
  let c (i : Word n × Fin n) : ℝ := if weight i.1 = k ∧ i.1 i.2 = β then 1 else 0
  have hsum (F : Word n × Fin n → ℝ) : ∑ i, c i * F i =
      ∑ x ∈ layer n k, ∑ j with x j = β, F (x, j) := by
    rw [Fintype.sum_prod_type, layer, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : weight x = k
    · simp only [c, hx, true_and, ite_true, ite_mul, one_mul, zero_mul, Finset.sum_filter]
    · simp [c, hx]
  have h := sum_eq_of_invariant (fun i : Word n × Fin n => Function.update i.1 i.2 !β) c
    (fun π => Equiv.prodCongr (π.arrowCongr (Equiv.refl Bool)).symm π.symm) ?_ ?_
    (k := neighbour k β) ?_ G
  · rw [hsum] at h
    rw [h]
    congr 1
    have h' := hsum fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, card_filter_eq] at h'
    rw [h', Finset.sum_congr rfl fun x hx => by rw [mem_layer.mp hx], Finset.sum_const, card_layer,
      nsmul_eq_mul]
  · intro π i
    funext l
    change Function.update (i.1 ∘ π) (π.symm i.2) (!β) l = Function.update i.1 i.2 (!β) (π l)
    by_cases hl : l = π.symm i.2
    · subst hl
      simp
    · rw [Function.update_of_ne hl, Function.update_of_ne fun h => hl (by rw [← h]; simp)]
      rfl
  · intro π i
    change (if weight (i.1 ∘ π) = k ∧ i.1 (π (π.symm i.2)) = β then (1 : ℝ) else 0) = _
    rw [weight_comp_perm, Equiv.apply_symm_apply]
  · intro i hi
    simp only [c, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi
    rw [weight_flip hi.2, hi.1]

/-! ### The middle layers -/

/-- Each middle layer is at least half as large as any other layer. -/
theorem choose_le_two_mul_mid (hn : 1 ≤ n) (l : ℕ) :
    n.choose l ≤ 2 * n.choose (mid n) ∧ n.choose l ≤ 2 * n.choose (mid n - 1) := by
  have h := Nat.choose_le_middle l n
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have ht : mid (2 * t) = t := by unfold mid; omega
    rw [show 2 * t / 2 = t by omega] at h
    rw [ht]
    refine ⟨by omega, h.trans ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have := Nat.choose_succ_right_eq (2 * (u + 1)) u
    rw [Nat.add_sub_cancel]
    rw [show 2 * (u + 1) - u = u + 2 by omega] at this
    nlinarith
  · have ht : mid (2 * t + 1) = t + 1 := by unfold mid; omega
    rw [show (2 * t + 1) / 2 = t by omega] at h
    rw [ht, Nat.add_sub_cancel, ← Nat.choose_symm_half]
    exact ⟨by rw [Nat.choose_symm_half]; omega, by rw [Nat.choose_symm_half]; omega⟩

end TrulyConcurrentDebate
