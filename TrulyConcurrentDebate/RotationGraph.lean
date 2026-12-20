module

public import TrulyConcurrentDebate.Fraction
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Regular graphs and their second eigenvalue

Dinur's constraint graphs are regular. A regular graph is given here by its rotation map. The edges
at each vertex are numbered by a finite type `L`. If the `i`-th edge at `v` leads to `w` and is the
`j`-th edge at `w`, the rotation map sends `(v, i)` to `(w, j)`. Applying it twice gives back
`(v, i)`. A self-loop is a fixed point.

Dinur writes `λ(G)` for the second largest absolute eigenvalue of the adjacency matrix. Here its
normalized form is an operator norm, `SpectralBound`: the averaging operator `avg` shrinks every
function with sum zero by the factor `λ`. The averaging operator is self-adjoint, so a bound on its
quadratic form gives the operator norm (`spectralBound_of_quadratic`). `inner_avg_iterate_le` is the
estimate in the proof of Dinur's Proposition 2.4, and `avg_iterate_eq` reads the iterated operator
as an average over walks.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Expander

open Finset

/-- A regular graph on `V` with the edges at each vertex numbered by `L`, given by its rotation
map. -/
structure RGraph (V L : Type*) where
  /-- The rotation map. -/
  rot : V × L → V × L
  rot_rot : ∀ e, rot (rot e) = e

namespace RGraph

variable {V L : Type*} (G : RGraph V L)

/-- The other end of an edge. -/
def head (e : V × L) : V := (G.rot e).1

/-- The rotation map as a permutation. -/
def rotEquiv : Equiv.Perm (V × L) := Function.Involutive.toPerm G.rot G.rot_rot

@[simp] theorem rotEquiv_apply (e : V × L) : G.rotEquiv e = G.rot e := rfl

/-- The end of the walk from `v` along a list of edge numbers. -/
def walk : V → List L → V
  | v, [] => v
  | v, i :: l => walk (G.head (v, i)) l

@[simp] theorem walk_nil (v : V) : G.walk v [] = v := rfl

@[simp] theorem walk_cons (v : V) (i : L) (l : List L) :
    G.walk v (i :: l) = G.walk (G.head (v, i)) l := rfl

theorem walk_append (v : V) (l l' : List L) : G.walk v (l ++ l') = G.walk (G.walk v l) l' := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih _

variable [Fintype L]

/-- The averaging operator: the average of a function over the neighbours of each vertex. -/
noncomputable def avg (f : V → ℝ) (v : V) : ℝ := (∑ i, f (G.head (v, i))) / Fintype.card L

theorem avg_add (f g : V → ℝ) (v : V) : G.avg (fun x => f x + g x) v = G.avg f v + G.avg g v := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_smul (c : ℝ) (f : V → ℝ) (v : V) : G.avg (fun x => c * f x) v = c * G.avg f v := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sub (f g : V → ℝ) (v : V) : G.avg (fun x => f x - g x) v = G.avg f v - G.avg g v := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_const [Nonempty L] (c : ℝ) (v : V) : G.avg (fun _ => c) v = c := by
  have : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_iterate_sub_const [Nonempty L] (g : V → ℝ) (c : ℝ) (s : ℕ) (v : V) :
    (G.avg^[s] fun x => g x - c) v = (G.avg^[s] g) v - c := by
  induction s generalizing v with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [show (G.avg^[s] fun x => g x - c) = fun x => (G.avg^[s] g) x - c from funext ih,
      G.avg_sub, G.avg_const]

/-- The iterated averaging operator is the average over walks. -/
theorem avg_iterate_eq (f : V → ℝ) (s : ℕ) (v : V) :
    (G.avg^[s] f) v = (∑ p : Fin s → L, f (G.walk v (List.ofFn p))) / Fintype.card L ^ s := by
  induction s generalizing v with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', avg]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ => L).sum_comp, Fintype.sum_prod_type, ← sum_div, div_div,
      pow_succ]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

variable [Fintype V]

theorem sum_rot (F : V × L → ℝ) : ∑ e, F (G.rot e) = ∑ e, F e :=
  Equiv.sum_comp G.rotEquiv F

/-- The sum over edges of a function of the two ends. -/
theorem sum_avg_mul (f g : V → ℝ) :
    ∑ v, f v * G.avg g v = (∑ e : V × L, f e.1 * g (G.head e)) / Fintype.card L := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [avg, mul_div_assoc', mul_sum]

/-- The averaging operator is self-adjoint. -/
theorem sum_mul_avg_comm (f g : V → ℝ) : ∑ v, f v * G.avg g v = ∑ v, G.avg f v * g v := by
  have h : ∑ e : V × L, f e.1 * g (G.head e) = ∑ e : V × L, g e.1 * f (G.head e) := by
    rw [← G.sum_rot]
    refine sum_congr rfl fun e _ => ?_
    simp only [head, G.rot_rot, mul_comm]
  simp only [mul_comm _ (g _)]
  rw [sum_avg_mul, sum_avg_mul, h]

theorem sum_avg [Nonempty L] (g : V → ℝ) : ∑ v, G.avg g v = ∑ v, g v := by
  have h := G.sum_mul_avg_comm (fun _ => 1) g
  simp only [one_mul] at h
  rw [h]
  simp only [G.avg_const, one_mul]

theorem sum_avg_iterate [Nonempty L] (g : V → ℝ) (s : ℕ) :
    ∑ v, (G.avg^[s] g) v = ∑ v, g v := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', sum_avg, ih]

/-- Averaging does not increase the sum of squares. -/
theorem sum_avg_sq_le [Nonempty L] (g : V → ℝ) : ∑ v, G.avg g v ^ 2 ≤ ∑ v, g v ^ 2 := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have h (v : V) : G.avg g v ^ 2 ≤ G.avg (fun x => g x ^ 2) v := by
    rw [avg, avg, div_pow, sq (Fintype.card L : ℝ), ← div_div, div_le_div_iff_of_pos_right hL,
      div_le_iff₀ hL]
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => g (G.head (v, i)))
    rw [card_univ] at this
    linarith
  calc ∑ v, G.avg g v ^ 2 ≤ ∑ v, G.avg (fun x => g x ^ 2) v := sum_le_sum fun v _ => h v
    _ = _ := G.sum_avg _

/-- **The normalized second eigenvalue**, as an operator norm: averaging shrinks every function
with sum zero by the factor `lam`. -/
def SpectralBound (lam : ℝ) : Prop :=
  ∀ g : V → ℝ, ∑ v, g v = 0 → ∑ v, G.avg g v ^ 2 ≤ lam ^ 2 * ∑ v, g v ^ 2

/-- A bound on the quadratic form of the averaging operator on functions with sum zero bounds the
operator norm, since the operator is self-adjoint. -/
theorem spectralBound_of_quadratic [Nonempty L] {c : ℝ} (hc : 0 < c)
    (h : ∀ g : V → ℝ, ∑ v, g v = 0 → |∑ v, g v * G.avg g v| ≤ c * ∑ v, g v ^ 2) :
    G.SpectralBound c := by
  intro g hg
  set a := G.avg g with ha
  have hsa : ∑ v, a v = 0 := by rw [ha, G.sum_avg, hg]
  set s := 1 / c with hs
  -- the quadratic form at `g ± s a`
  have hq (σ : ℝ) : ∑ v, (g v + σ * a v) * G.avg (fun x => g x + σ * a x) v =
      ∑ v, g v * G.avg g v + 2 * σ * ∑ v, a v ^ 2 + σ ^ 2 * ∑ v, a v * G.avg a v := by
    have h₁ : ∑ v, g v * G.avg a v = ∑ v, a v ^ 2 := by
      rw [G.sum_mul_avg_comm]
      exact sum_congr rfl fun v _ => by rw [← ha, sq]
    have h₂ : ∑ v, a v * G.avg g v = ∑ v, a v ^ 2 := sum_congr rfl fun v _ => by rw [← ha, sq]
    simp only [G.avg_add, G.avg_smul]
    have : ∀ v, (g v + σ * a v) * (G.avg g v + σ * G.avg a v) = g v * G.avg g v +
        σ * (g v * G.avg a v) + σ * (a v * G.avg g v) + σ ^ 2 * (a v * G.avg a v) := fun v => by
      ring
    simp only [this, sum_add_distrib, ← mul_sum, h₁, h₂]
    ring
  have hsum (σ : ℝ) : ∑ v, (g v + σ * a v) = 0 := by
    rw [sum_add_distrib, ← mul_sum, hg, hsa, mul_zero, add_zero]
  have hsq (σ : ℝ) : ∑ v, (g v + σ * a v) ^ 2 =
      ∑ v, g v ^ 2 + 2 * σ * ∑ v, g v * a v + σ ^ 2 * ∑ v, a v ^ 2 := by
    have : ∀ v, (g v + σ * a v) ^ 2 = g v ^ 2 + 2 * σ * (g v * a v) + σ ^ 2 * a v ^ 2 :=
      fun v => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
  have h₁ := (le_abs_self _).trans (h _ (hsum s))
  have h₂ := neg_le_of_abs_le (h _ (hsum (-s)))
  rw [hq, hsq] at h₁ h₂
  set A := ∑ v, a v ^ 2
  set B := ∑ v, g v ^ 2
  have hcs : c * s = 1 := by rw [hs]; field_simp
  have key : 4 * s * A ≤ 2 * c * B + 2 * c * s ^ 2 * A := by linarith
  have h₃ := mul_le_mul_of_nonneg_left key hc.le
  have e₁ : c * (4 * s * A) = 4 * A := by linear_combination (4 * A) * hcs
  have e₂ : c * (2 * c * B + 2 * c * s ^ 2 * A) = 2 * c ^ 2 * B + 2 * A := by
    linear_combination (2 * A * (c * s + 1)) * hcs
  rw [e₁, e₂] at h₃
  linarith

theorem SpectralBound.iterate [Nonempty L] {lam : ℝ} (hG : G.SpectralBound lam) (s : ℕ)
    (g : V → ℝ) (hg : ∑ v, g v = 0) :
    ∑ v, (G.avg^[s] g) v ^ 2 ≤ lam ^ (2 * s) * ∑ v, g v ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    calc ∑ v, G.avg (G.avg^[s] g) v ^ 2 ≤ lam ^ 2 * ∑ v, (G.avg^[s] g) v ^ 2 :=
          hG _ (by rw [G.sum_avg_iterate, hg])
      _ ≤ lam ^ 2 * (lam ^ (2 * s) * ∑ v, g v ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

/-- **The estimate in the proof of Dinur's Proposition 2.4.** The part of `f` along the constant
function gives the first term, and the rest shrinks by `lam` at each step. -/
theorem inner_avg_iterate_le [Nonempty V] [Nonempty L] {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : G.SpectralBound lam) (f : V → ℝ) (s : ℕ) :
    ∑ v, f v * (G.avg^[s] f) v ≤
      (∑ v, f v) ^ 2 / Fintype.card V + lam ^ s * ∑ v, f v ^ 2 := by
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set m := (∑ v, f v) / Fintype.card V with hm
  set g : V → ℝ := fun x => f x - m with hg
  have hsg : ∑ v, g v = 0 := by
    simp only [hg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hm]
    field_simp
    ring
  have hsplit : ∀ v, (G.avg^[s] f) v = m + (G.avg^[s] g) v := fun v => by
    rw [hg, G.avg_iterate_sub_const]
    ring
  have hgsq : ∑ v, g v ^ 2 ≤ ∑ v, f v ^ 2 := by
    have : ∑ v, g v ^ 2 = ∑ v, f v ^ 2 - (∑ v, f v) ^ 2 / Fintype.card V := by
      simp only [hg, sub_sq, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
        card_univ, nsmul_eq_mul, hm]
      field_simp
      ring
    rw [this]
    have : 0 ≤ (∑ v, f v) ^ 2 / Fintype.card V := by positivity
    linarith
  -- Cauchy–Schwarz for the part with sum zero
  have hcs : (∑ v, f v * (G.avg^[s] g) v) ^ 2 ≤ (lam ^ s * ∑ v, f v ^ 2) ^ 2 := by
    calc (∑ v, f v * (G.avg^[s] g) v) ^ 2 ≤ (∑ v, f v ^ 2) * ∑ v, (G.avg^[s] g) v ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ v, f v ^ 2) * (lam ^ (2 * s) * ∑ v, f v ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun v _ => sq_nonneg _)
          exact (SpectralBound.iterate G hG s g hsg).trans
            (mul_le_mul_of_nonneg_left hgsq (pow_nonneg hlam _))
      _ = _ := by ring
  have hle := abs_le_of_sq_le_sq' hcs (mul_nonneg (pow_nonneg hlam _)
    (sum_nonneg fun v _ => sq_nonneg _))
  have hfirst : ∑ v, f v * m = (∑ v, f v) ^ 2 / Fintype.card V := by
    rw [← sum_mul, hm]
    ring
  calc ∑ v, f v * (G.avg^[s] f) v = ∑ v, f v * m + ∑ v, f v * (G.avg^[s] g) v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => by rw [hsplit, mul_add]
    _ ≤ _ := by rw [hfirst]; linarith [hle.2]

/-- The quadratic form is bounded by the spectral bound on functions with sum zero. -/
theorem SpectralBound.sum_mul_avg_le [Nonempty L] {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : G.SpectralBound lam) (f : V → ℝ) (hf : ∑ v, f v = 0) :
    ∑ v, f v * G.avg f v ≤ lam * ∑ v, f v ^ 2 := by
  have h : (∑ v, f v * G.avg f v) ^ 2 ≤ (lam * ∑ v, f v ^ 2) ^ 2 := by
    calc (∑ v, f v * G.avg f v) ^ 2 ≤ (∑ v, f v ^ 2) * ∑ v, G.avg f v ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ v, f v ^ 2) * (lam ^ 2 * ∑ v, f v ^ 2) :=
          mul_le_mul_of_nonneg_left (hG f hf) (sum_nonneg fun v _ => sq_nonneg _)
      _ = _ := by ring
  exact (abs_le_of_sq_le_sq' h (mul_nonneg hlam (sum_nonneg fun v _ => sq_nonneg _))).2

/-- The quadratic form of the averaging operator is at most the squared norm, in absolute value. -/
theorem abs_sum_mul_avg_le [Nonempty L] (f : V → ℝ) :
    |∑ v, f v * G.avg f v| ≤ ∑ v, f v ^ 2 := by
  have h : (∑ v, f v * G.avg f v) ^ 2 ≤ (∑ v, f v ^ 2) ^ 2 := by
    calc (∑ v, f v * G.avg f v) ^ 2 ≤ (∑ v, f v ^ 2) * ∑ v, G.avg f v ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ v, f v ^ 2) * ∑ v, f v ^ 2 :=
          mul_le_mul_of_nonneg_left (G.sum_avg_sq_le f) (sum_nonneg fun v _ => sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq h (sum_nonneg fun v _ => sq_nonneg _)

/-- The quadratic form is bounded by the spectral bound on functions with sum zero, in absolute
value. -/
theorem SpectralBound.abs_sum_mul_avg_le [Nonempty L] {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : G.SpectralBound lam) (f : V → ℝ) (hf : ∑ v, f v = 0) :
    |∑ v, f v * G.avg f v| ≤ lam * ∑ v, f v ^ 2 := by
  have h : (∑ v, f v * G.avg f v) ^ 2 ≤ (lam * ∑ v, f v ^ 2) ^ 2 := by
    calc (∑ v, f v * G.avg f v) ^ 2 ≤ (∑ v, f v ^ 2) * ∑ v, G.avg f v ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ v, f v ^ 2) * (lam ^ 2 * ∑ v, f v ^ 2) :=
          mul_le_mul_of_nonneg_left (hG f hf) (sum_nonneg fun v _ => sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq h (mul_nonneg hlam (sum_nonneg fun v _ => sq_nonneg _))

/-- **Edge expansion from the second eigenvalue**, the easy half of Cheeger's inequality: at least
`(1 - λ) d |S| |V ∖ S| / |V|` edges leave a set `S`. -/
theorem SpectralBound.card_cut [Nonempty L] [DecidableEq V] {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : G.SpectralBound lam) (S : Finset V) :
    (1 - lam) * Fintype.card L * #S * #Sᶜ ≤
      Fintype.card V * #{e : V × L | e.1 ∈ S ∧ G.head e ∉ S} := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · have : #S = 0 := Nat.eq_zero_of_le_zero (hV ▸ card_le_univ S)
    rw [this, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV
  have hd : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℝ := (Fintype.card V : ℝ)
  set d : ℝ := (Fintype.card L : ℝ)
  set k : ℝ := (#S : ℝ)
  set c : ℝ := (#{e : V × L | e.1 ∈ S ∧ G.head e ∉ S} : ℝ)
  set I : ℝ := (#{e : V × L | e.1 ∈ S ∧ G.head e ∈ S} : ℝ)
  have hm : (#Sᶜ : ℝ) = N - k := by
    have := card_add_card_compl S
    simp only [N, k]
    rw [← this]
    push_cast
    ring
  let x : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hx : ∑ v, x v = k := by simp [x, k]
  have hx₂ : ∑ v, x v ^ 2 = k := by
    rw [← hx]
    exact sum_congr rfl fun v _ => by simp only [x]; split_ifs <;> norm_num
  have hI : ∑ e : V × L, x e.1 * x (G.head e) = I := by
    simp only [x, I, mul_ite, mul_one, mul_zero, ← ite_and]
    rw [sum_boole]
    congr 2
    ext e
    simp [and_comm]
  have hsplit : I + c = k * d := by
    have h₁ := card_filter_add_card_filter_not (s := ({e : V × L | e.1 ∈ S} : Finset (V × L)))
      (fun e => G.head e ∈ S)
    have h₂ : ({e : V × L | e.1 ∈ S} : Finset (V × L)) = S ×ˢ univ := by
      ext e
      simp
    rw [filter_filter, filter_filter, h₂, card_product, card_univ] at h₁
    simp only [I, c, k, d]
    exact_mod_cast h₁
  -- the function with sum zero
  set p := k / N with hp
  let f : V → ℝ := fun v => x v - p
  have hf : ∑ v, f v = 0 := by
    simp only [f, sum_sub_distrib, hx, sum_const, card_univ, nsmul_eq_mul, hp]
    field_simp
    ring
  have hf₂ : ∑ v, f v ^ 2 = k * (N - k) / N := by
    simp only [f, sub_sq, sum_add_distrib, sum_sub_distrib, hx₂, ← sum_mul, hx, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, hp]
    field_simp
    ring
  have hfa : ∑ v, f v * G.avg f v = I / d - k * k / N := by
    have hav (v : V) : G.avg f v = G.avg x v - p := by
      simp only [f]
      rw [G.avg_sub, G.avg_const]
    simp only [hav]
    have e₁ : ∑ v, x v * G.avg x v = I / d := by rw [sum_avg_mul, hI]
    have e₂ : ∑ v, G.avg x v = k := by rw [G.sum_avg, hx]
    calc ∑ v, f v * (G.avg x v - p) =
          ∑ v, x v * G.avg x v - p * ∑ v, x v - p * ∑ v, G.avg x v + p * p * N := by
          simp only [f, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum]
          rw [← sum_mul]
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [e₁, e₂, hx, hp]
          field_simp
          ring
  have key := SpectralBound.sum_mul_avg_le G hlam hG f hf
  rw [hfa, hf₂] at key
  rw [hm]
  have hI' : I = k * d - c := by linarith
  rw [hI'] at key
  have e₁ : (k * d - c) / d - k * k / N = (N * (k * d - c) - d * k * k) / (d * N) := by
    field_simp
  have e₂ : lam * (k * (N - k) / N) = lam * d * k * (N - k) / (d * N) := by
    field_simp
  rw [e₁, e₂, div_le_div_iff_of_pos_right (by positivity)] at key
  linarith

end RGraph

end TrulyConcurrentDebate.Expander
