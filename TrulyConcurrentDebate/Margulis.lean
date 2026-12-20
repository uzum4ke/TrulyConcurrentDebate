module

public import TrulyConcurrentDebate.RotationGraph
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Margulis–Gabber–Galil expanders

Dinur's Lemma 2.2 asks for a polynomial-time constructible family of regular graphs of constant
degree whose edge expansion is bounded below. The formalisation uses the graphs of Margulis, Gabber
and Galil on the torus `Z_n × Z_n`, in the form and with the proof of Hoory, Linial and Wigderson,
*Expander graphs and their applications*, Section 8. Each vertex `z` is joined to `T₁ z`,
`T₁ z + e₁`, `T₂ z`, `T₂ z + e₂` and to its images under the four inverse maps, where
`T₁ (x, y) = (x + 2y, y)` and `T₂ (x, y) = (x, y + 2x)`.

Hoory, Linial and Wigderson prove in full "a slightly weaker bound on λ that is still smaller than
8" than the bound `5√2` of Gabber and Galil. That bound, `7.3`, suffices, and it is the one proved
here: `spectralBound` gives the normalized bound `73/80`. The proof is theirs. The Fourier transform
on `Z_n × Z_n` turns the quadratic form into one about the transform (their Theorem 8.7). Weights
`γ ∈ {4/5, 1, 5/4}` from a partial order bound it term by term (their Theorem 8.8). The case
analysis of their Proposition 8.9 handles the points inside the diamond `|z₁| + |z₂| < n/2`, and the
cosines handle the points outside. Points on the boundary of the diamond are counted outside.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Expander.Margulis

open Finset ComplexConjugate

variable {n : ℕ}

/-- The torus `Z_n × Z_n`. -/
abbrev Pt (n : ℕ) := ZMod n × ZMod n

/-- `T₁ (x, y) = (x + 2y, y)`. -/
def t1 (z : Pt n) : Pt n := (z.1 + 2 * z.2, z.2)

/-- The inverse of `T₁`. -/
def t1' (z : Pt n) : Pt n := (z.1 - 2 * z.2, z.2)

/-- `T₂ (x, y) = (x, y + 2x)`. -/
def t2 (z : Pt n) : Pt n := (z.1, z.2 + 2 * z.1)

/-- The inverse of `T₂`. -/
def t2' (z : Pt n) : Pt n := (z.1, z.2 - 2 * z.1)

/-- `e₁ = (1, 0)`. -/
def e1 : Pt n := (1, 0)

/-- `e₂ = (0, 1)`. -/
def e2 : Pt n := (0, 1)

@[simp] theorem t1_t1' (z : Pt n) : t1 (t1' z) = z := by simp [t1, t1']
@[simp] theorem t1'_t1 (z : Pt n) : t1' (t1 z) = z := by simp [t1, t1']
@[simp] theorem t2_t2' (z : Pt n) : t2 (t2' z) = z := by simp [t2, t2']
@[simp] theorem t2'_t2 (z : Pt n) : t2' (t2 z) = z := by simp [t2, t2']

/-- `T₁` as a permutation. -/
def t1Equiv : Pt n ≃ Pt n := ⟨t1, t1', t1'_t1, t1_t1'⟩

/-- `T₂` as a permutation. -/
def t2Equiv : Pt n ≃ Pt n := ⟨t2, t2', t2'_t2, t2_t2'⟩

/-- `z ↦ T₁ z + e₁` as a permutation. -/
def t1e : Pt n ≃ Pt n :=
  ⟨fun z => t1 z + e1, fun w => t1' (w - e1), fun z => by simp, fun w => by simp⟩

/-- `z ↦ T₂ z + e₂` as a permutation. -/
def t2e : Pt n ≃ Pt n :=
  ⟨fun z => t2 z + e2, fun w => t2' (w - e2), fun z => by simp, fun w => by simp⟩

/-- The eight neighbours of a vertex. -/
def step : Fin 8 → Pt n → Pt n
  | 0 => t1
  | 1 => t1'
  | 2 => fun z => t1 z + e1
  | 3 => fun z => t1' (z - e1)
  | 4 => t2
  | 5 => t2'
  | 6 => fun z => t2 z + e2
  | _ => fun z => t2' (z - e2)

/-- The number of the same edge at the other end. -/
def partner : Fin 8 → Fin 8
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | _ => 6

/-- **The Margulis–Gabber–Galil graph** on `Z_n × Z_n`, regular of degree 8 (Hoory, Linial and
Wigderson, Construction 8.1). -/
def graph (n : ℕ) : RGraph (Pt n) (Fin 8) where
  rot e := (step e.2 e.1, partner e.2)
  rot_rot e := by
    obtain ⟨z, i⟩ := e
    fin_cases i <;> simp [step, partner]

/-- The quadratic form of the averaging operator, in the form of Hoory, Linial and Wigderson's
inequality (12). -/
theorem sum_mul_avg [NeZero n] (g : Pt n → ℝ) : ∑ z, g z * (graph n).avg g z =
    (∑ z, g z * (g (t1 z) + g (t1 z + e1) + g (t2 z) + g (t2 z + e2))) / 4 := by
  have h₁ : ∑ z, g z * g (t1' z) = ∑ z, g (t1 z) * g z := by
    rw [← t1Equiv.sum_comp]
    simp [t1Equiv]
  have h₂ : ∑ z, g z * g (t1' (z - e1)) = ∑ z, g (t1 z + e1) * g z := by
    rw [← (t1Equiv.trans (Equiv.addRight e1)).sum_comp]
    simp [t1Equiv]
  have h₃ : ∑ z, g z * g (t2' z) = ∑ z, g (t2 z) * g z := by
    rw [← t2Equiv.sum_comp]
    simp [t2Equiv]
  have h₄ : ∑ z, g z * g (t2' (z - e2)) = ∑ z, g (t2 z + e2) * g z := by
    rw [← (t2Equiv.trans (Equiv.addRight e2)).sum_comp]
    simp [t2Equiv]
  have hexp : ∀ z, g z * (graph n).avg g z = (g z * g (t1 z) + g z * g (t1' z) +
      g z * g (t1 z + e1) + g z * g (t1' (z - e1)) + g z * g (t2 z) + g z * g (t2' z) +
      g z * g (t2 z + e2) + g z * g (t2' (z - e2))) / 8 := fun z => by
    simp only [RGraph.avg, RGraph.head, graph, Fin.sum_univ_eight, Fintype.card_fin]
    simp only [step]
    push_cast
    ring
  simp only [hexp, ← sum_div, sum_add_distrib, h₁, h₂, h₃, h₄]
  simp only [mul_add, sum_add_distrib, mul_comm (g (t1 _)), mul_comm (g (t1 _ + e1)),
    mul_comm (g (t2 _)), mul_comm (g (t2 _ + e2))]
  ring

/-! ### The Fourier transform on `Z_n × Z_n` -/

variable [NeZero n]

/-- The standard character `a ↦ exp (2πia/n)`. -/
noncomputable abbrev chi (a : ZMod n) : ℂ := ZMod.stdAddChar a

/-- The pairing `⟨x, y⟩ = x₁y₁ + x₂y₂`. -/
def pair (x y : Pt n) : ZMod n := x.1 * y.1 + x.2 * y.2

/-- The Fourier transform `f̂(y) = ∑ₓ f(x) ω^{-⟨x, y⟩}`. -/
noncomputable def hat (f : Pt n → ℂ) (y : Pt n) : ℂ := ∑ x, f x * chi (-pair x y)

theorem chi_add (a b : ZMod n) : chi (a + b) = chi a * chi b := AddChar.map_add_eq_mul _ a b

theorem norm_chi (a : ZMod n) : ‖chi a‖ = 1 := by
  simp [chi, ZMod.stdAddChar_apply]

theorem conj_chi (a : ZMod n) : conj (chi a) = chi (-a) := by
  rw [chi, chi, AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
  have := norm_chi a
  rw [chi] at this
  rw [this]
  simp

theorem sum_chi_pair (u : Pt n) :
    ∑ y : Pt n, chi (pair u y) = if u = 0 then (n : ℂ) ^ 2 else 0 := by
  have h₁ := AddChar.sum_mulShift u.1 (ZMod.isPrimitive_stdAddChar n)
  have h₂ := AddChar.sum_mulShift u.2 (ZMod.isPrimitive_stdAddChar n)
  have hsplit : ∑ y : Pt n, chi (pair u y) =
      (∑ a : ZMod n, ZMod.stdAddChar (a * u.1)) * ∑ b : ZMod n, ZMod.stdAddChar (b * u.2) := by
    rw [sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [pair, chi_add, mul_comm u.1, mul_comm u.2]
  rw [hsplit, h₁, h₂, ZMod.card]
  obtain ⟨u₁, u₂⟩ := u
  by_cases hu₁ : u₁ = 0 <;> by_cases hu₂ : u₂ = 0 <;> simp [hu₁, hu₂, sq]

/-- **Plancherel's identity** (Hoory, Linial and Wigderson, Proposition 8.6 (b)). -/
theorem sum_hat_mul_conj (f g : Pt n → ℂ) :
    ∑ y, hat f y * conj (hat g y) = (n : ℂ) ^ 2 * ∑ x, f x * conj (g x) := by
  calc ∑ y, hat f y * conj (hat g y) =
        ∑ y, ∑ x, ∑ x', f x * conj (g x') * chi (pair (x' - x) y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [hat, hat, map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
        rw [map_mul, conj_chi, neg_neg]
        have : pair (x' - x) y = -pair x y + pair x' y := by
          simp only [pair, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [this, chi_add]
        ring
    _ = ∑ x, ∑ x', f x * conj (g x') * ∑ y, chi (pair (x' - x) y) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x' _ => (mul_sum _ _ _).symm
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [sum_chi_pair, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        ring

theorem hat_add (f g : Pt n → ℂ) (y : Pt n) :
    hat (fun z => f z + g z) y = hat f y + hat g y := by
  simp only [hat, add_mul, sum_add_distrib]

/-- **The shift property** (Hoory, Linial and Wigderson, Proposition 8.6 (e)), for a permutation
whose inverse is adjoint to `ψ` up to the character of `c`. -/
theorem hat_comp (φ : Pt n ≃ Pt n) (ψ : Pt n → Pt n) (c : Pt n → ZMod n)
    (h : ∀ w y, pair (φ.symm w) y = pair w (ψ y) - c y) (f : Pt n → ℂ) (y : Pt n) :
    hat (fun z => f (φ z)) y = chi (c y) * hat f (ψ y) := by
  simp only [hat]
  rw [← φ.symm.sum_comp, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Equiv.apply_symm_apply, h, neg_sub, sub_eq_add_neg, chi_add]
  ring

theorem chi_zero : chi (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _

theorem hat_t1 (f : Pt n → ℂ) (y : Pt n) : hat (fun z => f (t1 z)) y = hat f (t2' y) := by
  have := hat_comp t1Equiv t2' (fun _ => 0) (fun w y => by
    simp only [t1Equiv, Equiv.coe_fn_symm_mk, pair, t1', t2', sub_zero]
    ring) f y
  rw [chi_zero, one_mul] at this
  exact this

theorem hat_t1_add (f : Pt n → ℂ) (y : Pt n) :
    hat (fun z => f (t1 z + e1)) y = chi y.1 * hat f (t2' y) :=
  hat_comp t1e t2' (fun y => y.1) (fun w y => by
    simp only [t1e, Equiv.coe_fn_symm_mk, pair, t1', t2', e1, Prod.fst_sub, Prod.snd_sub]
    ring) f y

theorem hat_t2 (f : Pt n → ℂ) (y : Pt n) : hat (fun z => f (t2 z)) y = hat f (t1' y) := by
  have := hat_comp t2Equiv t1' (fun _ => 0) (fun w y => by
    simp only [t2Equiv, Equiv.coe_fn_symm_mk, pair, t1', t2', sub_zero]
    ring) f y
  rw [chi_zero, one_mul] at this
  exact this

theorem hat_t2_add (f : Pt n → ℂ) (y : Pt n) :
    hat (fun z => f (t2 z + e2)) y = chi y.2 * hat f (t1' y) :=
  hat_comp t2e t1' (fun y => y.2) (fun w y => by
    simp only [t2e, Equiv.coe_fn_symm_mk, pair, t1', t2', e2, Prod.fst_sub, Prod.snd_sub]
    ring) f y

/-! ### The cosine factor -/

/-- The distance of a residue from `0` on the cycle `Z_n`. -/
def cab (x : ZMod n) : ℕ := x.valMinAbs.natAbs

theorem two_mul_cab_le (x : ZMod n) : 2 * cab x ≤ n := by
  have := ZMod.natAbs_valMinAbs_le x
  rw [cab]
  omega

/-- `|cos(πt/n)|`, written with the distance of `t` from `0`. -/
noncomputable def cf (t : ZMod n) : ℝ := Real.cos (Real.pi * cab t / n)

theorem cf_nonneg (t : ZMod n) : 0 ≤ cf t := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h := two_mul_cab_le t
  have h' : (cab t : ℝ) ≤ n / 2 := by
    rw [le_div_iff₀ two_pos]
    exact_mod_cast (by omega : cab t * 2 ≤ n)
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have : 0 ≤ Real.pi * cab t / n := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_iff₀ hn]
    nlinarith [Real.pi_pos]

omit [NeZero n] in
theorem cf_le_one (t : ZMod n) : cf t ≤ 1 := Real.cos_le_one _

/-- `|1 + ω^t| = 2|cos(πt/n)|`. -/
theorem norm_one_add_chi (t : ZMod n) : ‖1 + chi t‖ = 2 * cf t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set v := t.valMinAbs with hv
  have hchi : chi t = Complex.exp (↑(2 * Real.pi * v / n) * Complex.I) := by
    rw [chi, ← ZMod.coe_valMinAbs t, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  set θ : ℝ := Real.pi * v / n with hθ
  have hsplit : 1 + chi t = Complex.exp (↑θ * Complex.I) * (2 * Complex.cos θ) := by
    rw [hchi, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have e₁ : ↑θ * Complex.I + -↑θ * Complex.I = 0 := by ring
    have e₂ : ↑θ * Complex.I + ↑θ * Complex.I = ↑(2 * Real.pi * v / n) * Complex.I := by
      rw [hθ]
      push_cast
      ring
    rw [e₁, e₂, Complex.exp_zero]
    ring
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, ← Complex.ofReal_cos,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
  congr 1
  have hθabs : |θ| = Real.pi * cab t / n := by
    rw [hθ, abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast, cab,
      Nat.cast_natAbs, Int.cast_abs, hv]
  rw [← Real.cos_abs, hθabs]
  exact abs_of_nonneg (cf_nonneg t)

/-! ### The weights of Hoory, Linial and Wigderson -/

/-- The partial order: `z` is above `w` if it is at least as far from `0` in both coordinates and
farther in one. -/
def Above (z w : Pt n) : Prop :=
  cab w.1 ≤ cab z.1 ∧ cab w.2 ≤ cab z.2 ∧ (cab w.1 < cab z.1 ∨ cab w.2 < cab z.2)

instance (z w : Pt n) : Decidable (Above z w) := by unfold Above; infer_instance

/-- The weight `γ(z, w)`: `5/4` if `z` is above `w`, `4/5` if below, and `1` otherwise. -/
noncomputable def gam (z w : Pt n) : ℝ :=
  if Above z w then 5 / 4 else if Above w z then 4 / 5 else 1

omit [NeZero n] in
theorem gam_mul (z w : Pt n) : gam z w * gam w z = 1 := by
  unfold gam
  by_cases h₁ : Above z w <;> by_cases h₂ : Above w z <;> simp only [h₁, h₂, ↓reduceIte] <;>
    first | (unfold Above at h₁ h₂; exfalso; omega) | norm_num

omit [NeZero n] in
theorem gam_pos (z w : Pt n) : 0 < gam z w := by
  unfold gam
  split_ifs <;> norm_num

omit [NeZero n] in
theorem gam_le (z w : Pt n) : gam z w ≤ 5 / 4 := by
  unfold gam
  split_ifs <;> norm_num

omit [NeZero n] in
/-- `2ab ≤ γ(z, w) a² + γ(w, z) b²`. -/
theorem two_mul_le_gam (a b : ℝ) (z w : Pt n) :
    2 * a * b ≤ gam z w * a ^ 2 + gam w z * b ^ 2 := by
  have h := gam_mul z w
  have e : gam w z * (gam z w * a - b) ^ 2 = gam z w * a ^ 2 + gam w z * b ^ 2 - 2 * a * b := by
    linear_combination (gam z w * a ^ 2 - 2 * a * b) * h
  have := mul_nonneg (gam_pos w z).le (sq_nonneg (gam z w * a - b))
  linarith

/-- The weight against a point that differs in one coordinate. -/
noncomputable def wt (X x : ℕ) : ℝ := if X < x then 5 / 4 else if x < X then 4 / 5 else 1

omit [NeZero n] in
theorem gam_of_snd {z w : Pt n} (h : w.2 = z.2) : gam z w = wt (cab w.1) (cab z.1) := by
  unfold gam wt
  by_cases h₁ : Above z w <;> by_cases h₂ : Above w z <;> simp only [h₁, h₂, ↓reduceIte] <;>
    unfold Above at h₁ h₂ <;> rw [h] at h₁ h₂ <;> split_ifs <;> first | rfl | (exfalso; omega)

omit [NeZero n] in
theorem gam_of_fst {z w : Pt n} (h : w.1 = z.1) : gam z w = wt (cab w.2) (cab z.2) := by
  unfold gam wt
  by_cases h₁ : Above z w <;> by_cases h₂ : Above w z <;> simp only [h₁, h₂, ↓reduceIte] <;>
    unfold Above at h₁ h₂ <;> rw [h] at h₁ h₂ <;> split_ifs <;> first | rfl | (exfalso; omega)

omit [NeZero n] in
theorem wt_of_lt {X x : ℕ} (h : X < x) : wt X x = 5 / 4 := by simp [wt, h]

omit [NeZero n] in
theorem wt_of_gt {X x : ℕ} (h : x < X) : wt X x = 4 / 5 := by
  simp [wt, h, not_lt.mpr h.le]

omit [NeZero n] in
theorem wt_of_eq {X x : ℕ} (h : X = x) : wt X x = 1 := by
  subst h
  simp [wt]

/-! ### Proposition 8.9: the points inside the diamond -/

/-- The centred representative of an integer of size less than `3n/2`. -/
theorem cab_cast (m : ℤ) (h₁ : -3 * (n : ℤ) < 2 * m) (h₂ : 2 * m ≤ 3 * n) :
    ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ -(n : ℤ) < 2 * (m + k * n) ∧ 2 * (m + k * n) ≤ n ∧
      cab (m : ZMod n) = (m + k * n).natAbs := by
  have key (k : ℤ) (hk₁ : -(n : ℤ) < 2 * (m + k * n)) (hk₂ : 2 * (m + k * n) ≤ n) :
      cab (m : ZMod n) = (m + k * n).natAbs := by
    have : (m : ZMod n).valMinAbs = m + k * n := by
      rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
      refine ⟨by push_cast; simp, by linarith, by linarith⟩
    rw [cab, this]
  by_cases ha : 2 * m ≤ -(n : ℤ)
  · exact ⟨1, by norm_num, by linarith, by linarith, key 1 (by linarith) (by linarith)⟩
  by_cases hb : (n : ℤ) < 2 * m
  · exact ⟨-1, by norm_num, by linarith, by linarith, key (-1) (by linarith) (by linarith)⟩
  exact ⟨0, by norm_num, by linarith, by linarith, key 0 (by linarith) (by linarith)⟩

section Comparisons

/-! The comparisons in the proof of Proposition 8.9, for the centred representatives `p, q` of a
point strictly inside the diamond. Each neighbour is `p ± 2q` or `q ± 2p` shifted by `k n`. -/

variable {N p q k k' : ℤ} (hp : -N < p * 2) (hp' : p * 2 ≤ N) (hq : -N < q * 2) (hq' : q * 2 ≤ N)
  (hin : 2 * ((p.natAbs : ℤ) + q.natAbs) < N)

include hp hp' hq hq' hin

theorem cmp_bigger (hk : k = -1 ∨ k = 0 ∨ k = 1) (hk' : k' = -1 ∨ k' = 0 ∨ k' = 1)
    (h₁ : -N < 2 * (q + 2 * p + k * N)) (h₂ : 2 * (q + 2 * p + k * N) ≤ N)
    (h₃ : -N < 2 * (q - 2 * p + k' * N)) (h₄ : 2 * (q - 2 * p + k' * N) ≤ N)
    (h : q.natAbs < p.natAbs) :
    q.natAbs < (q + 2 * p + k * N).natAbs ∧ q.natAbs < (q - 2 * p + k' * N).natAbs := by
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega

theorem cmp_split (hk : k = -1 ∨ k = 0 ∨ k = 1) (hk' : k' = -1 ∨ k' = 0 ∨ k' = 1)
    (h₁ : -N < 2 * (p + 2 * q + k * N)) (h₂ : 2 * (p + 2 * q + k * N) ≤ N)
    (h₃ : -N < 2 * (p - 2 * q + k' * N)) (h₄ : 2 * (p - 2 * q + k' * N) ≤ N)
    (h : q.natAbs < p.natAbs) (h' : 0 < q.natAbs) :
    (p.natAbs < (p + 2 * q + k * N).natAbs ∧ (p - 2 * q + k' * N).natAbs < p.natAbs) ∨
      ((p + 2 * q + k * N).natAbs < p.natAbs ∧ p.natAbs < (p - 2 * q + k' * N).natAbs) := by
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega

omit hq hq' hin in
theorem cmp_zero (hk : k = -1 ∨ k = 0 ∨ k = 1) (hk' : k' = -1 ∨ k' = 0 ∨ k' = 1)
    (h₁ : -N < 2 * (p + 2 * q + k * N)) (h₂ : 2 * (p + 2 * q + k * N) ≤ N)
    (h₃ : -N < 2 * (p - 2 * q + k' * N)) (h₄ : 2 * (p - 2 * q + k' * N) ≤ N)
    (h : q.natAbs = 0) :
    (p + 2 * q + k * N).natAbs = p.natAbs ∧ (p - 2 * q + k' * N).natAbs = p.natAbs := by
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega

theorem cmp_equal (hk : k = -1 ∨ k = 0 ∨ k = 1) (hk' : k' = -1 ∨ k' = 0 ∨ k' = 1)
    (h₁ : -N < 2 * (p + 2 * q + k * N)) (h₂ : 2 * (p + 2 * q + k * N) ≤ N)
    (h₃ : -N < 2 * (p - 2 * q + k' * N)) (h₄ : 2 * (p - 2 * q + k' * N) ≤ N)
    (h : p.natAbs = q.natAbs) (h' : 0 < p.natAbs) :
    (p.natAbs < (p + 2 * q + k * N).natAbs ∧ (p - 2 * q + k' * N).natAbs = p.natAbs) ∨
      ((p + 2 * q + k * N).natAbs = p.natAbs ∧ p.natAbs < (p - 2 * q + k' * N).natAbs) := by
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> omega

end Comparisons

/-- **Proposition 8.9** in the form used: inside the diamond, the four weights add up to at most
`3/α + α = 73/20`. -/
theorem sum_gam_inside (z : Pt n) (hz : z ≠ 0) (hin : 2 * (cab z.1 + cab z.2) < n) :
    gam z (t2' z) + gam z (t2 z) + gam z (t1' z) + gam z (t1 z) ≤ 73 / 20 := by
  set p := z.1.valMinAbs with hp
  set q := z.2.valMinAbs with hq
  have hp₁ := ZMod.valMinAbs_mem_Ioc z.1
  have hq₁ := ZMod.valMinAbs_mem_Ioc z.2
  rw [← hp, Set.mem_Ioc] at hp₁
  rw [← hq, Set.mem_Ioc] at hq₁
  have hz₁ : z.1 = ((p : ℤ) : ZMod n) := by rw [hp, ZMod.coe_valMinAbs]
  have hz₂ : z.2 = ((q : ℤ) : ZMod n) := by rw [hq, ZMod.coe_valMinAbs]
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hz (Prod.ext (by rw [hz₁, h.1]; simp) (by rw [hz₂, h.2]; simp))
  -- the four neighbours as casts of integers
  obtain ⟨k₁, hk₁, hk₁', hk₁'', h₁⟩ := cab_cast (n := n) (p + 2 * q) (by linarith) (by linarith)
  obtain ⟨k₂, hk₂, hk₂', hk₂'', h₂⟩ := cab_cast (n := n) (p - 2 * q) (by linarith) (by linarith)
  obtain ⟨k₃, hk₃, hk₃', hk₃'', h₃⟩ := cab_cast (n := n) (q + 2 * p) (by linarith) (by linarith)
  obtain ⟨k₄, hk₄, hk₄', hk₄'', h₄⟩ := cab_cast (n := n) (q - 2 * p) (by linarith) (by linarith)
  have e₁ : (t1 z).1 = ((p + 2 * q : ℤ) : ZMod n) := by simp [t1, hz₁, hz₂]
  have e₂ : (t1' z).1 = ((p - 2 * q : ℤ) : ZMod n) := by simp [t1', hz₁, hz₂]
  have e₃ : (t2 z).2 = ((q + 2 * p : ℤ) : ZMod n) := by simp [t2, hz₁, hz₂]
  have e₄ : (t2' z).2 = ((q - 2 * p : ℤ) : ZMod n) := by simp [t2', hz₁, hz₂]
  rw [gam_of_fst (z := z) (w := t2' z) rfl, gam_of_fst (z := z) (w := t2 z) rfl,
    gam_of_snd (z := z) (w := t1' z) rfl, gam_of_snd (z := z) (w := t1 z) rfl, e₁, e₂, e₃, e₄,
    h₁, h₂, h₃, h₄]
  have ha : cab z.1 = p.natAbs := rfl
  have hb : cab z.2 = q.natAbs := rfl
  rw [ha, hb] at hin ⊢
  -- the comparisons of Proposition 8.9
  have hin' : 2 * ((p.natAbs : ℤ) + q.natAbs) < n := by exact_mod_cast hin
  have hin'' : 2 * ((q.natAbs : ℤ) + p.natAbs) < n := by linarith
  have FB (h : q.natAbs < p.natAbs) :=
    cmp_bigger hp₁.1 hp₁.2 hq₁.1 hq₁.2 hin' hk₃ hk₄ hk₃' hk₃'' (by linarith) (by linarith) h
  have FA (h : p.natAbs < q.natAbs) := cmp_bigger hq₁.1 hq₁.2 hp₁.1 hp₁.2 hin'' hk₁ hk₂ hk₁'
    hk₁'' (by linarith) (by linarith) h
  have FA₂ (h : q.natAbs < p.natAbs) (h' : 0 < q.natAbs) :=
    cmp_split hp₁.1 hp₁.2 hq₁.1 hq₁.2 hin' hk₁ hk₂ hk₁' hk₁'' hk₂' hk₂'' h h'
  have FB₂ (h : p.natAbs < q.natAbs) (h' : 0 < p.natAbs) :=
    cmp_split hq₁.1 hq₁.2 hp₁.1 hp₁.2 hin'' hk₃ hk₄ hk₃' hk₃'' hk₄' hk₄'' h h'
  have FA₀ (h : q.natAbs = 0) := cmp_zero hp₁.1 hp₁.2 hk₁ hk₂ hk₁' hk₁'' hk₂' hk₂'' h
  have FB₀ (h : p.natAbs = 0) := cmp_zero hq₁.1 hq₁.2 hk₃ hk₄ hk₃' hk₃'' hk₄' hk₄'' h
  have FE₁ (h : p.natAbs = q.natAbs) (h' : 0 < p.natAbs) :=
    cmp_equal hp₁.1 hp₁.2 hq₁.1 hq₁.2 hin' hk₁ hk₂ hk₁' hk₁'' hk₂' hk₂'' h h'
  have FE₂ (h : q.natAbs = p.natAbs) (h' : 0 < q.natAbs) :=
    cmp_equal hq₁.1 hq₁.2 hp₁.1 hp₁.2 hin'' hk₃ hk₄ hk₃' hk₃'' hk₄' hk₄'' h h'
  rcases lt_trichotomy p.natAbs q.natAbs with hab | hab | hab
  · obtain ⟨hA₁, hA₂⟩ := FA hab
    rw [wt_of_gt hA₁, wt_of_gt hA₂]
    rcases Nat.eq_zero_or_pos p.natAbs with h0 | h0
    · obtain ⟨hB₁, hB₂⟩ := FB₀ h0
      rw [wt_of_eq hB₁, wt_of_eq hB₂]
      norm_num
    · rcases FB₂ hab h0 with ⟨hB₁, hB₂⟩ | ⟨hB₁, hB₂⟩
      · rw [wt_of_gt hB₁, wt_of_lt hB₂]
        norm_num
      · rw [wt_of_lt hB₁, wt_of_gt hB₂]
        norm_num
  · have h0 : 0 < p.natAbs := by
      rcases hpq with h | h
      · exact Int.natAbs_pos.mpr h
      · rw [hab]
        exact Int.natAbs_pos.mpr h
    have hA := FE₁ hab h0
    have hB := FE₂ hab.symm (hab ▸ h0)
    have hA' : wt (p - 2 * q + k₂ * n).natAbs p.natAbs + wt (p + 2 * q + k₁ * n).natAbs p.natAbs =
        9 / 5 := by
      rcases hA with ⟨hA₁, hA₂⟩ | ⟨hA₁, hA₂⟩
      · rw [wt_of_gt hA₁, wt_of_eq hA₂]
        norm_num
      · rw [wt_of_eq hA₁, wt_of_gt hA₂]
        norm_num
    have hB' : wt (q - 2 * p + k₄ * n).natAbs q.natAbs + wt (q + 2 * p + k₃ * n).natAbs q.natAbs =
        9 / 5 := by
      rcases hB with ⟨hB₁, hB₂⟩ | ⟨hB₁, hB₂⟩
      · rw [wt_of_gt hB₁, wt_of_eq hB₂]
        norm_num
      · rw [wt_of_eq hB₁, wt_of_gt hB₂]
        norm_num
    linarith
  · obtain ⟨hB₁, hB₂⟩ := FB hab
    rw [wt_of_gt hB₁, wt_of_gt hB₂]
    rcases Nat.eq_zero_or_pos q.natAbs with h0 | h0
    · obtain ⟨hA₁, hA₂⟩ := FA₀ h0
      rw [wt_of_eq hA₁, wt_of_eq hA₂]
      norm_num
    · rcases FA₂ hab h0 with ⟨hA₁, hA₂⟩ | ⟨hA₁, hA₂⟩
      · rw [wt_of_gt hA₁, wt_of_lt hA₂]
        norm_num
      · rw [wt_of_lt hA₁, wt_of_gt hA₂]
        norm_num

/-! ### The bound -/

/-- Outside the diamond the two cosines add up to at most `√2 < 73/50`. -/
theorem cf_add_cf_le (z : Pt n) (hout : n ≤ 2 * (cab z.1 + cab z.2)) :
    cf z.1 + cf z.2 ≤ 73 / 50 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ha := two_mul_cab_le z.1
  have hb := two_mul_cab_le z.2
  have ha' : (2 * cab z.1 : ℝ) ≤ n := by exact_mod_cast ha
  have hb' : (2 * cab z.2 : ℝ) ≤ n := by exact_mod_cast hb
  have hout' : (n : ℝ) ≤ 2 * (cab z.1 + cab z.2) := by exact_mod_cast hout
  set θ := Real.pi * cab z.1 / n with hθ
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ Real.pi / 2 := by
    rw [hθ, div_le_div_iff₀ hn two_pos]
    nlinarith [Real.pi_pos]
  have hsin : cf z.2 ≤ Real.sin θ := by
    rw [← Real.cos_pi_div_two_sub, cf]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) ?_ ?_
    · rw [div_le_iff₀ hn]
      nlinarith [Real.pi_pos]
    · rw [hθ, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
      nlinarith [Real.pi_pos]
  have hsq : (Real.cos θ + Real.sin θ) ^ 2 ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ - Real.cos θ)]
  have hle : Real.cos θ + Real.sin θ ≤ 73 / 50 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have : cf z.1 = Real.cos θ := rfl
  linarith

/-- The coefficient of `G(z)²` after the weights are applied (Hoory, Linial and Wigderson,
inequality (15), with `73/20` in place of `5√2/2`). -/
theorem coeff_le (z : Pt n) (hz : z ≠ 0) :
    cf z.1 * (gam z (t2' z) + gam z (t2 z)) + cf z.2 * (gam z (t1' z) + gam z (t1 z)) ≤
      73 / 20 := by
  have g₁ := gam_pos z (t2' z)
  have g₂ := gam_pos z (t2 z)
  have g₃ := gam_pos z (t1' z)
  have g₄ := gam_pos z (t1 z)
  by_cases hin : 2 * (cab z.1 + cab z.2) < n
  · have := sum_gam_inside z hz hin
    have h₁ := mul_le_mul_of_nonneg_right (cf_le_one z.1) (add_pos g₁ g₂).le
    have h₂ := mul_le_mul_of_nonneg_right (cf_le_one z.2) (add_pos g₃ g₄).le
    linarith
  · have hc := cf_add_cf_le z (by omega)
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (gam_le z (t2' z)) (gam_le z (t2 z)))
      (cf_nonneg z.1)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (gam_le z (t1' z)) (gam_le z (t1 z)))
      (cf_nonneg z.2)
    nlinarith [cf_nonneg z.1, cf_nonneg z.2]

/-- **Theorem 8.8** of Hoory, Linial and Wigderson, with `73/20` in place of `5√2/2`. -/
theorem weighted_le (G : Pt n → ℝ) (h0 : G 0 = 0) :
    ∑ y, G y * (2 * cf y.1 * G (t2' y) + 2 * cf y.2 * G (t1' y)) ≤
      73 / 20 * ∑ y, G y ^ 2 := by
  have step (y : Pt n) : G y * (2 * cf y.1 * G (t2' y) + 2 * cf y.2 * G (t1' y)) ≤
      cf y.1 * (gam y (t2' y) * G y ^ 2) + cf y.1 * (gam (t2' y) y * G (t2' y) ^ 2) +
      (cf y.2 * (gam y (t1' y) * G y ^ 2) + cf y.2 * (gam (t1' y) y * G (t1' y) ^ 2)) := by
    have a := mul_le_mul_of_nonneg_left (two_mul_le_gam (G y) (G (t2' y)) y (t2' y))
      (cf_nonneg y.1)
    have b := mul_le_mul_of_nonneg_left (two_mul_le_gam (G y) (G (t1' y)) y (t1' y))
      (cf_nonneg y.2)
    nlinarith
  have r₁ : ∑ y, cf y.1 * (gam (t2' y) y * G (t2' y) ^ 2) =
      ∑ y, cf y.1 * (gam y (t2 y) * G y ^ 2) := by
    rw [← t2Equiv.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    simp only [t2Equiv, Equiv.coe_fn_mk, t2'_t2]
    rfl
  have r₂ : ∑ y, cf y.2 * (gam (t1' y) y * G (t1' y) ^ 2) =
      ∑ y, cf y.2 * (gam y (t1 y) * G y ^ 2) := by
    rw [← t1Equiv.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    simp only [t1Equiv, Equiv.coe_fn_mk, t1'_t1]
    rfl
  have point (y : Pt n) : cf y.1 * (gam y (t2' y) * G y ^ 2) + cf y.1 * (gam y (t2 y) * G y ^ 2) +
      (cf y.2 * (gam y (t1' y) * G y ^ 2) + cf y.2 * (gam y (t1 y) * G y ^ 2)) ≤
      73 / 20 * G y ^ 2 := by
    by_cases hy : y = 0
    · subst hy
      simp [h0]
    · have := mul_le_mul_of_nonneg_right (coeff_le y hy) (sq_nonneg (G y))
      linarith
  calc ∑ y, G y * (2 * cf y.1 * G (t2' y) + 2 * cf y.2 * G (t1' y)) ≤
        ∑ y, (cf y.1 * (gam y (t2' y) * G y ^ 2) + cf y.1 * (gam (t2' y) y * G (t2' y) ^ 2) +
        (cf y.2 * (gam y (t1' y) * G y ^ 2) + cf y.2 * (gam (t1' y) y * G (t1' y) ^ 2))) :=
        sum_le_sum fun y _ => step y
    _ = ∑ y, (cf y.1 * (gam y (t2' y) * G y ^ 2) + cf y.1 * (gam y (t2 y) * G y ^ 2) +
        (cf y.2 * (gam y (t1' y) * G y ^ 2) + cf y.2 * (gam y (t1 y) * G y ^ 2))) := by
        simp only [sum_add_distrib, r₁, r₂]
    _ ≤ ∑ y, 73 / 20 * G y ^ 2 := sum_le_sum fun y _ => point y
    _ = _ := (mul_sum _ _ _).symm

/-- **Theorem 8.3** of Hoory, Linial and Wigderson, with `73/20` in place of `5√2/2`, and with an
absolute value. -/
theorem abs_quadratic_le (g : Pt n → ℝ) (hg : ∑ z, g z = 0) :
    |∑ z, g z * (g (t1 z) + g (t1 z + e1) + g (t2 z) + g (t2 z + e2))| ≤
      73 / 20 * ∑ z, g z ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set f : Pt n → ℂ := fun z => (g z : ℂ) with hf
  set h : Pt n → ℝ := fun z => g (t1 z) + g (t1 z + e1) + g (t2 z) + g (t2 z + e2) with hh
  set F := hat f with hF
  have hH (y : Pt n) : hat (fun z => (h z : ℂ)) y =
      F (t2' y) * (1 + chi y.1) + F (t1' y) * (1 + chi y.2) := by
    have : (fun z => (h z : ℂ)) = fun z => (f (t1 z) + f (t1 z + e1)) +
        (f (t2 z) + f (t2 z + e2)) := by
      funext z
      simp only [hh, hf]
      push_cast
      ring
    rw [this, hat_add, hat_add (fun z => f (t1 z)), hat_add (fun z => f (t2 z)), hat_t1,
      hat_t1_add, hat_t2, hat_t2_add]
    ring
  have hP : ((∑ z, g z * h z : ℝ) : ℂ) * (n : ℂ) ^ 2 =
      ∑ y, F y * conj (hat (fun z => (h z : ℂ)) y) := by
    rw [hF, sum_hat_mul_conj]
    push_cast
    simp only [Complex.conj_ofReal]
    ring
  have hP₂ : ∑ y, ‖F y‖ ^ 2 = (n : ℝ) ^ 2 * ∑ z, g z ^ 2 := by
    have := sum_hat_mul_conj f f
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at this
    exact_mod_cast this
  have hG0 : ‖F 0‖ = 0 := by
    have : F 0 = ∑ x, f x := by
      simp only [hF, hat, pair, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, neg_zero,
        chi_zero, mul_one]
    rw [this, hf, ← Complex.ofReal_sum, hg]
    simp
  have hbound : ‖∑ y, F y * conj (hat (fun z => (h z : ℂ)) y)‖ ≤
      ∑ y, ‖F y‖ * (2 * cf y.1 * ‖F (t2' y)‖ + 2 * cf y.2 * ‖F (t1' y)‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_conj, hH]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_one_add_chi, norm_one_add_chi]
    ring
  have hw := weighted_le (fun y => ‖F y‖) hG0
  rw [← hP, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
    at hbound
  rw [hP₂] at hw
  have := hbound.trans hw
  rw [hh] at this
  beta_reduce at this
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hn2
  linarith

/-- **The Margulis–Gabber–Galil graph is an expander** (Hoory, Linial and Wigderson,
Theorem 8.2, with the bound `7.3` that they prove in full): its normalized second eigenvalue is at
most `73/80`. -/
theorem spectralBound : (graph n).SpectralBound (73 / 80) := by
  refine (graph n).spectralBound_of_quadratic (by norm_num) fun g hg => ?_
  rw [sum_mul_avg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := abs_quadratic_le g hg
  linarith

end TrulyConcurrentDebate.Expander.Margulis
