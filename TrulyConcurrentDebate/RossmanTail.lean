module

public import TrulyConcurrentDebate.Rossman

/-!
# Rossman's tail bound

Rossman, *The average sensitivity of bounded-depth formulas*, Theorem 10, in the form with explicit
constants: "For every depth `d + 1` formula `Φ` and `ℓ > 0`,
`P[q(Φ) ≤ 1/(14^{d+1} ℓ)] ≤ |Φ| · C^d / exp(e^{-2} d ℓ^{1/d})`".

The statement here (`TailBound`) writes `ℓ = L^d`, which avoids real powers, and has `44` in place
of `14`, as `stop` does. The constant `C` (`tailConst`) is Rossman's. The proof is Rossman's
induction on `d` with his events `A`, `B_i` and `C_{i,j}`, whose probabilities are bounded by the
induction hypothesis and Lemma 9.

A formula of depth at most `d + 1` here may have depth less than `d + 1`, its gates may have no
inputs, and a gate's inputs may be literals. The statement is for formulas whose top is a gate: a
literal has `|Φ| = 0` gates. Inputs that are literals never contribute to the events.
-/

@[expose] public section

open MeasureTheory

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-! ### Formulas -/

theorem size_gate (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    (WideFormula.gate c ι φ).size = 1 + ∑ i, (φ i).size := rfl

theorem depth_gate (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    (WideFormula.gate c ι φ).depth = 1 + Finset.univ.sup fun i => (φ i).depth := rfl

theorem one_le_size_gate (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    (1 : ℝ) ≤ (WideFormula.gate c ι φ).size := by
  rw [size_gate]
  exact_mod_cast Nat.le_add_right 1 _

theorem depth_child_le (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) {d : ℕ}
    (h : (WideFormula.gate c ι φ).depth ≤ d + 1) (i : ι) : (φ i).depth ≤ d := by
  have := Finset.le_sup (f := fun i => (φ i).depth) (Finset.mem_univ i)
  rw [depth_gate] at h
  omega

/-- A literal has decision-tree depth at most one. -/
theorem treeDepth_leaf (s : Source n) (ρ : Partial n) :
    treeDepth (fun y => (WideFormula.leaf s).Eval (fill ρ y)) ≤ 1 := by
  refine (treeDepth_fill_le (fun y => (WideFormula.leaf s).Eval y) ρ).trans ?_
  refine (treeDepth_le (hasTree_of_depends s.support fun x y h => ?_)).trans
    (Source.card_support_le s)
  change s.eval x = true ↔ s.eval y = true
  rw [Source.eval_congr s h]

theorem stop_of_depth_zero (ω : Fin n → Bool × ℝ) (Ψ : WideFormula n) (h : Ψ.depth ≤ 0) :
    stop ω Ψ = 1 := by
  cases Ψ with
  | leaf s => rfl
  | gate c ι φ =>
    rw [depth_gate] at h
    omega

theorem treeDepth_of_depth_zero (Ψ : WideFormula n) (h : Ψ.depth ≤ 0) (ρ : Partial n) :
    treeDepth (fun y => Ψ.Eval (fill ρ y)) ≤ 1 := by
  cases Ψ with
  | leaf s => exact treeDepth_leaf s ρ
  | gate c ι φ =>
    rw [depth_gate] at h
    omega

/-- "`q(Ψ) = 1/14` for each depth 1 subformula `Ψ`", with `44` in place of `14`. -/
theorem stop_of_depth_le_one (ω : Fin n → Bool × ℝ) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) (h : (WideFormula.gate c ι φ).depth ≤ 1) :
    stop ω (.gate c ι φ) = 1 / 44 := by
  have hchild (j : ι) : (φ j).depth ≤ 0 := depth_child_le c φ (d := 0) h j
  have hP : pStop ω φ = 1 :=
    le_antisymm (pStop_le_one φ ω) ((Finset.le_fold_min _).mpr
      ⟨le_rfl, fun j _ => (stop_of_depth_zero ω (φ j) (hchild j)).ge⟩)
  have hK : kOf φ (restr 1 ω) = 1 :=
    max_eq_left (Finset.sup_le fun j _ => treeDepth_of_depth_zero (φ j) (hchild j) _)
  rw [stop_gate, hP, hK]
  norm_num

theorem one_div_le_stop (ω : Fin n → Bool × ℝ) (Ψ : WideFormula n) (h : Ψ.depth ≤ 1) :
    1 / 44 ≤ stop ω Ψ := by
  cases Ψ with
  | leaf s =>
    rw [stop_leaf]
    norm_num
  | gate c ι φ => exact (stop_of_depth_le_one ω c φ h).ge

theorem stop_of_one_lt (ω : Fin n → Bool × ℝ) (Ψ : WideFormula n) (h : Ψ.depth ≤ 1)
    {ρ : Partial n} (hD : 1 < treeDepth fun y => Ψ.Eval (fill ρ y)) : stop ω Ψ = 1 / 44 := by
  cases Ψ with
  | leaf s => exact absurd (treeDepth_leaf s ρ) (not_le.mpr hD)
  | gate c ι φ => exact stop_of_depth_le_one ω c φ h

theorem law_le_of_forall_notMem {S : Set (Fin n → Bool × ℝ)} (h : ∀ ω, ω ∉ S) (a : ENNReal) :
    law n S ≤ a := by
  rw [Set.eq_empty_of_forall_notMem h, measure_empty]
  exact zero_le

/-! ### Rossman's constant -/

/-- `2x ≤ e^x`. -/
theorem two_mul_le_exp (x : ℝ) : 2 * x ≤ Real.exp x := by
  rcases le_or_gt 0 x with hx | hx
  · nlinarith [Real.quadratic_le_exp_of_nonneg hx, sq_nonneg (x - 1)]
  · linarith [Real.exp_pos x]

theorem exp_sub_one_eq (x : ℝ) : Real.exp (x - 1) = Real.exp (-2) * Real.exp (x + 1) := by
  rw [← Real.exp_add]
  ring_nf

/-- `e^{i-1} - (i+1)e^{-2} ≥ e^{-2}·i`; in particular it is nonnegative. -/
theorem exponent_b (i : ℕ) :
    Real.exp (-2) * i ≤ Real.exp ((i : ℝ) - 1) - (i + 1) * Real.exp (-2) := by
  rw [exp_sub_one_eq]
  have h := mul_le_mul_of_nonneg_left (two_mul_le_exp ((i : ℝ) + 1)) (Real.exp_pos (-2)).le
  nlinarith [Real.exp_pos (-2)]

/-- `(j+1)e^{i-1} - (i+j+2)e^{-2} ≥ e^{-2}·(i+j)`; in particular it is nonnegative. -/
theorem exponent_c (i j : ℕ) :
    Real.exp (-2) * (i + j) ≤ (j + 1) * Real.exp ((i : ℝ) - 1) - (i + j + 2) * Real.exp (-2) := by
  rw [exp_sub_one_eq]
  have h₁ := mul_le_mul_of_nonneg_left (two_mul_le_exp ((i : ℝ) + 1)) (Real.exp_pos (-2)).le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ j + 1)
  have h₃ : 0 ≤ Real.exp (-2) * (i * j) := by positivity
  nlinarith

/-- The terms `1/exp(e^{i-1} - (i+1)e^{-2})` of Rossman's constant. -/
noncomputable def bTerm (i : ℕ) : ℝ :=
  Real.exp (-(Real.exp ((i : ℝ) - 1) - (i + 1) * Real.exp (-2)))

/-- The terms `1/exp((j+1)e^{i-1} - (i+j+2)e^{-2})` of Rossman's constant. -/
noncomputable def cTerm (i j : ℕ) : ℝ :=
  Real.exp (-((j + 1) * Real.exp ((i : ℝ) - 1) - (i + j + 2) * Real.exp (-2)))

/-- Rossman's constant: "`C = 1 + Σ_{i=0}^∞ (1/exp(e^{i−1} − (i+1)e^{−2}) +
Σ_{j=0}^∞ 1/exp((j+1)e^{i−1} − (i+j+2)e^{−2})) ≈ 7.83`". -/
noncomputable def tailConst : ℝ := 1 + ∑' i, bTerm i + ∑' p : ℕ × ℕ, cTerm p.1 p.2

theorem bTerm_pos (i : ℕ) : 0 < bTerm i := Real.exp_pos _

theorem cTerm_pos (i j : ℕ) : 0 < cTerm i j := Real.exp_pos _

/-- The ratio of the geometric bounds on the terms. -/
noncomputable def ratio : ℝ := Real.exp (-Real.exp (-2))

theorem ratio_nonneg : 0 ≤ ratio := (Real.exp_pos _).le

theorem ratio_lt_one : ratio < 1 := by
  rw [ratio, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos _))

theorem bTerm_le (i : ℕ) : bTerm i ≤ ratio ^ i := by
  rw [ratio, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [exponent_b i])

theorem cTerm_le (i j : ℕ) : cTerm i j ≤ ratio ^ i * ratio ^ j := by
  rw [ratio, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [exponent_c i j])

theorem summable_bTerm : Summable bTerm :=
  Summable.of_nonneg_of_le (fun i => (bTerm_pos i).le) bTerm_le
    (summable_geometric_of_lt_one ratio_nonneg ratio_lt_one)

theorem summable_cTerm : Summable fun p : ℕ × ℕ => cTerm p.1 p.2 :=
  Summable.of_nonneg_of_le (fun p => (cTerm_pos p.1 p.2).le) (fun p => cTerm_le p.1 p.2)
    ((summable_geometric_of_lt_one ratio_nonneg ratio_lt_one).mul_of_nonneg
      (summable_geometric_of_lt_one ratio_nonneg ratio_lt_one) (fun i => pow_nonneg ratio_nonneg i)
      fun i => pow_nonneg ratio_nonneg i)

theorem one_le_tailConst : 1 ≤ tailConst := by
  have h₁ : 0 ≤ ∑' i, bTerm i := tsum_nonneg fun i => (bTerm_pos i).le
  have h₂ : 0 ≤ ∑' p : ℕ × ℕ, cTerm p.1 p.2 := tsum_nonneg fun p => (cTerm_pos p.1 p.2).le
  unfold tailConst
  linarith

theorem tailConst_pos : 0 < tailConst := one_pos.trans_le one_le_tailConst

/-- "`C > exp(e^{-1})`". -/
theorem exp_exp_le_tailConst : Real.exp (Real.exp (-1)) ≤ tailConst := by
  have hb : Real.exp (-Real.exp (-1)) ≤ bTerm 0 := by
    unfold bTerm
    simp only [Nat.cast_zero, zero_sub, zero_add, one_mul]
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-2)])
  have hc : Real.exp (-Real.exp (-1)) ≤ cTerm 0 0 := by
    unfold cTerm
    simp only [Nat.cast_zero, zero_sub, zero_add, one_mul, add_zero]
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-2)])
  have hb' : bTerm 0 ≤ ∑' i, bTerm i :=
    summable_bTerm.le_tsum 0 fun j _ => (bTerm_pos j).le
  have hc' : cTerm (0, 0).1 (0, 0).2 ≤ ∑' p : ℕ × ℕ, cTerm p.1 p.2 :=
    summable_cTerm.le_tsum (0, 0) fun p _ => (cTerm_pos p.1 p.2).le
  -- `y = exp(e^{-1}) ≤ 2`, so `y ≤ 1 + 2/y`
  set y := Real.exp (Real.exp (-1)) with hy
  have hy₀ : 0 < y := Real.exp_pos _
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : Real.exp (1 / 2) < 2 := by
    have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hy₂ : y ≤ 2 := (Real.exp_le_exp.mpr he).trans hhalf.le
  have hinv : Real.exp (-Real.exp (-1)) = y⁻¹ := Real.exp_neg _
  have hyy : y ≤ 1 + 2 * y⁻¹ := by
    have : y * y ≤ y + 2 := by nlinarith
    calc y = y * y / y := by field_simp
      _ ≤ (y + 2) / y := by gcongr
      _ = 1 + 2 * y⁻¹ := by field_simp
  unfold tailConst
  simp only at hc'
  rw [hinv] at hb hc
  linarith

/-- The bound is at least one when `L < e`: "the theorem is trivial if `ℓ < e^d`". -/
theorem one_le_tail_rhs {d : ℕ} {s L : ℝ} (hs : 1 ≤ s) (hL : L < Real.exp 1) :
    1 ≤ s * tailConst ^ d / Real.exp (Real.exp (-2) * d * L) := by
  rw [one_le_div (Real.exp_pos _)]
  have h : Real.exp (-2) * Real.exp 1 = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hd : 0 ≤ Real.exp (-2) * d := by positivity
  calc Real.exp (Real.exp (-2) * d * L) ≤ Real.exp (d * Real.exp (-1)) := by
        apply Real.exp_le_exp.mpr
        rw [← h]
        nlinarith [mul_nonneg hd (sub_nonneg.mpr hL.le)]
    _ = Real.exp (Real.exp (-1)) ^ d := Real.exp_natCast_mul _ _
    _ ≤ tailConst ^ d := pow_le_pow_left₀ (Real.exp_pos _).le exp_exp_le_tailConst d
    _ ≤ s * tailConst ^ d := le_mul_of_one_le_left (pow_nonneg tailConst_pos.le d) hs

/-! ### The statement -/

/-- **Theorem 10** (Rossman), "more precisely", at depth `d + 1`: "For every depth `d + 1` formula
`Φ` and `ℓ > 0`, `P[q(Φ) ≤ 1/(14^{d+1} ℓ)] ≤ |Φ| C^d / exp(e^{−2} d ℓ^{1/d})`", for a formula whose
top is a gate, with `ℓ = L^d` and `44` in place of `14`. -/
def TailBound (n d : ℕ) : Prop :=
  ∀ (c : Bool) (ι : Type) [Fintype ι] (φ : ι → WideFormula n),
    (WideFormula.gate c ι φ).depth ≤ d + 1 → ∀ L : ℝ,
      law n {ω | stop ω (.gate c ι φ) ≤ 1 / (44 ^ (d + 1) * L ^ d)} ≤
        ENNReal.ofReal ((WideFormula.gate c ι φ).size * tailConst ^ d /
          Real.exp (Real.exp (-2) * d * L))

/-! ### The base case -/

/-- A child in the base case: Lemma 6 at `p(Φ) = 1/44`. -/
theorem child_base (Ψ : WideFormula n) (L : ℝ) :
    law n {ω | stop ω Ψ ≤ 1 / 44 ∧
        ⌈L⌉₊ ≤ treeDepth fun y => Ψ.Eval (fill (restr (stop ω Ψ) ω) y)} ≤
      ENNReal.ofReal (Ψ.size * Real.exp (-L)) := by
  cases Ψ with
  | leaf s =>
    refine law_le_of_forall_notMem (fun ω hω => ?_) _
    obtain ⟨h, -⟩ := hω
    rw [stop_leaf] at h
    norm_num at h
  | gate c ι φ =>
    refine (lemma9_stop c φ (1 / 44) ⌈L⌉₊).trans ?_
    refine (mul_le_mul_of_nonneg_left prob_le_one zero_le).trans ?_
    rw [mul_one]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : Real.exp (-(⌈L⌉₊ : ℝ)) ≤ Real.exp (-L) :=
      Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil L))
    have h₂ := one_le_size_gate c φ
    nlinarith [Real.exp_pos (-L)]

/-- **Theorem 10**, the base case `d = 1`: "`q(Ψ) = 1/14` for each depth 1 subformula `Ψ` of `Φ`;
hence `p(Φ) = 1/14`". -/
theorem tailBound_one : TailBound n 1 := by
  intro c ι _ φ hdep L
  have hsize := one_le_size_gate c φ
  rcases lt_or_ge L (Real.exp 1) with hLe | hLe
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (one_le_tail_rhs hsize hLe))
  have hL₁ : 1 < L := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hL₀ : 0 < L := by linarith
  have hchild (j : ι) : (φ j).depth ≤ 1 := depth_child_le c φ hdep j
  have hcover : {ω | stop ω (.gate c ι φ) ≤ 1 / (44 ^ (1 + 1) * L ^ 1)} ⊆
      ⋃ j, {ω | stop ω (φ j) ≤ 1 / 44 ∧
        ⌈L⌉₊ ≤ treeDepth fun y => (φ j).Eval (fill (restr (stop ω (φ j)) ω) y)} := by
    intro ω hω
    have hP : 1 / 44 ≤ pStop ω φ := (Finset.le_fold_min _).mpr
      ⟨by norm_num, fun j _ => one_div_le_stop ω (φ j) (hchild j)⟩
    have hK₁ : (1 : ℝ) ≤ kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast one_le_kOf _ _
    rw [Set.mem_ofPred_eq, stop_gate, div_le_div_iff₀ (by positivity) (by positivity)] at hω
    have hKL : L ≤ kOf φ (restr (pStop ω φ) ω) := by
      have h₁ : 44 * L ≤ pStop ω φ * (44 ^ (1 + 1) * L ^ 1) :=
        calc 44 * L = 1 / 44 * (44 ^ (1 + 1) * L ^ 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)
      linarith
    have hK : 1 < kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast hL₁.trans_le hKL
    obtain ⟨j, hj⟩ := exists_eq_kOf φ hK
    have hj₁ : 1 < treeDepth fun y => (φ j).Eval (fill (restr (pStop ω φ) ω) y) := hj ▸ hK
    refine Set.mem_iUnion.mpr ⟨j, (stop_of_one_lt ω (φ j) (hchild j) hj₁).le, ?_⟩
    calc ⌈L⌉₊ ≤ kOf φ (restr (pStop ω φ) ω) := Nat.ceil_le.mpr hKL
      _ = _ := hj.symm
      _ ≤ _ := treeDepth_le_of_refines (fun y => (φ j).Eval y)
          (restr_refines (pStop_le_stop φ ω j) ω)
  have hS : (∑ j, ((φ j).size : ℝ)) ≤ (WideFormula.gate c ι φ).size := by
    rw [size_gate]
    push_cast
    linarith
  calc law n {ω | stop ω (.gate c ι φ) ≤ 1 / (44 ^ (1 + 1) * L ^ 1)}
      ≤ law n (⋃ j, {ω | stop ω (φ j) ≤ 1 / 44 ∧
          ⌈L⌉₊ ≤ treeDepth fun y => (φ j).Eval (fill (restr (stop ω (φ j)) ω) y)}) :=
        measure_mono hcover
    _ ≤ ∑ j, law n {ω | stop ω (φ j) ≤ 1 / 44 ∧
          ⌈L⌉₊ ≤ treeDepth fun y => (φ j).Eval (fill (restr (stop ω (φ j)) ω) y)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, ENNReal.ofReal ((φ j).size * Real.exp (-L)) :=
        Finset.sum_le_sum fun j _ => child_base (φ j) L
    _ = ENNReal.ofReal ((∑ j, ((φ j).size : ℝ)) * Real.exp (-L)) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h₁ : Real.exp (-L) ≤ (Real.exp (Real.exp (-2) * (1 : ℕ) * L))⁻¹ := by
          rw [← Real.exp_neg]
          apply Real.exp_le_exp.mpr
          have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          push_cast
          nlinarith
        have h₂ : (0 : ℝ) ≤ ∑ j, ((φ j).size : ℝ) := by positivity
        rw [div_eq_mul_inv, pow_one]
        calc (∑ j, ((φ j).size : ℝ)) * Real.exp (-L)
            ≤ (WideFormula.gate c ι φ).size * (Real.exp (Real.exp (-2) * (1 : ℕ) * L))⁻¹ :=
              mul_le_mul hS h₁ (Real.exp_pos _).le (by linarith)
          _ ≤ (WideFormula.gate c ι φ).size * tailConst *
                (Real.exp (Real.exp (-2) * (1 : ℕ) * L))⁻¹ := by
              gcongr
              exact le_mul_of_one_le_right (by linarith) one_le_tailConst

/-! ### The induction step -/

/-- Rossman's times `α_i = 1/(14^d e^{1-i} ℓ^{(d-1)/d})` at depth `d = m + 1`, with `ℓ = L^d` and
`44` in place of `14`, written `e^x/(44^{m+1} L^m)` for `x = i - 1`. -/
noncomputable def thr (m : ℕ) (L x : ℝ) : ℝ := Real.exp x / (44 ^ (m + 1) * L ^ m)

theorem thr_pos (m : ℕ) {L : ℝ} (hL : 0 < L) (x : ℝ) : 0 < thr m L x := by
  unfold thr
  positivity

theorem thr_mono (m : ℕ) {L : ℝ} (hL : 0 < L) {x y : ℝ} (h : x ≤ y) : thr m L x ≤ thr m L y :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h) (by positivity)

theorem exists_le_thr (m : ℕ) {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : s ≤ 1) :
    ∃ N : ℕ, s ≤ thr m L N := by
  have hA : (0 : ℝ) < 44 ^ (m + 1) * L ^ m := by positivity
  refine ⟨⌈44 ^ (m + 1) * L ^ m⌉₊, hs.trans ?_⟩
  rw [thr, le_div_iff₀ hA, one_mul]
  calc 44 ^ (m + 1) * L ^ m ≤ ⌈44 ^ (m + 1) * L ^ m⌉₊ := Nat.le_ceil _
    _ ≤ ⌈44 ^ (m + 1) * L ^ m⌉₊ + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

/-- `k_0 = e^{-1} ℓ^{1/d} ≥ 1` when `ℓ ≥ e^d`. -/
theorem one_le_k (i : ℕ) {L : ℝ} (hL : Real.exp 1 ≤ L) : 1 ≤ Real.exp ((i : ℝ) - 1) * L := by
  have h₁ : Real.exp (-1) ≤ Real.exp ((i : ℝ) - 1) :=
    Real.exp_le_exp.mpr (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have h₂ : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc 1 = Real.exp (-1) * Real.exp 1 := h₂.symm
    _ ≤ Real.exp ((i : ℝ) - 1) * L := mul_le_mul h₁ hL (Real.exp_pos 1).le (Real.exp_pos _).le

/-- Rossman's event `A`: `p(Φ) ≤ α_0`. -/
def eventA (m : ℕ) (L : ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    Set (Fin n → Bool × ℝ) :=
  {ω | pStop ω φ ≤ thr m L (-1)}

/-- Rossman's event `B_i`: some input `Ψ` has `q(Ψ) ≤ α_{i+1}` and `D(Ψ↾R_{q(Ψ)}) ≥ k_i`. As the
depth is a whole number, `D ≥ k_i` is written `D ≥ ⌊k_i⌋ + 1` where the claim gives `D > k_i`. -/
def eventB (m : ℕ) (L : ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) (i : ℕ) :
    Set (Fin n → Bool × ℝ) :=
  ⋃ j, {ω | stop ω (φ j) ≤ thr m L i ∧ ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 ≤
    treeDepth fun y => (φ j).Eval (fill (restr (stop ω (φ j)) ω) y)}

/-- Rossman's event `C_{i,j}`: some input `Ψ` has `α_{i+j+1} < q(Ψ) ≤ α_{i+j+2}` and
`D(Ψ↾R_{α_{i+1}}) ≥ k_i`. -/
def eventC (m : ℕ) (L : ℝ) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) (i j : ℕ) :
    Set (Fin n → Bool × ℝ) :=
  ⋃ j', {ω | thr m L ((i : ℝ) + j) < stop ω (φ j') ∧ stop ω (φ j') ≤ thr m L ((i : ℝ) + j + 1) ∧
    ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 ≤
      treeDepth fun y => (φ j').Eval (fill (restr (thr m L i) ω) y)}

/-- **Claim** (Rossman): "If `q(Φ) ≤ 1/(14^{d+1} ℓ)`, then `A ∨ ⋁_i (B_i ∨ ⋁_j C_{i,j})`". -/
theorem tail_cover (m : ℕ) (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) {L : ℝ}
    (hL : Real.exp 1 ≤ L) {ω : Fin n → Bool × ℝ}
    (hω : stop ω (.gate c ι φ) ≤ 1 / (44 ^ (m + 1 + 1) * L ^ (m + 1))) :
    ω ∈ eventA m L φ ∪ (⋃ i, eventB m L φ i) ∪ ⋃ p : ℕ × ℕ, eventC m L φ p.1 p.2 := by
  classical
  have hL₀ : 0 < L := (Real.exp_pos 1).trans_le hL
  by_cases hA : pStop ω φ ≤ thr m L (-1)
  · exact Or.inl (Or.inl hA)
  rw [not_le] at hA
  have hP₁ : pStop ω φ ≤ 1 := pStop_le_one φ ω
  -- "there exists a unique `i` such that `α_i < p(Φ) ≤ α_{i+1}`"
  have hex : ∃ i : ℕ, pStop ω φ ≤ thr m L i := exists_le_thr m hL₀ hP₁
  set i := Nat.find hex with hidef
  have hi : pStop ω φ ≤ thr m L i := Nat.find_spec hex
  have hlow : thr m L ((i : ℝ) - 1) < pStop ω φ := by
    rcases Nat.eq_zero_or_pos i with h₀ | hpos
    · rw [h₀, Nat.cast_zero, zero_sub]
      exact hA
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      rw [not_le, ← hidef, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at h
      exact h
  -- "`k(Φ) > α_i 14^d ℓ = k_i`"
  have hK₁ : (1 : ℝ) ≤ kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast one_le_kOf _ _
  rw [stop_gate, div_le_iff₀ (by positivity)] at hω
  have hki : Real.exp ((i : ℝ) - 1) * L < kOf φ (restr (pStop ω φ) ω) := by
    have h₁ : Real.exp ((i : ℝ) - 1) * L =
        thr m L ((i : ℝ) - 1) * (44 ^ (m + 1 + 1) * L ^ (m + 1) / 44) := by
      unfold thr
      field_simp
      ring
    have h₂ : 1 / (44 ^ (m + 1 + 1) * L ^ (m + 1)) * (44 * kOf φ (restr (pStop ω φ) ω)) *
        (44 ^ (m + 1 + 1) * L ^ (m + 1) / 44) = kOf φ (restr (pStop ω φ) ω) := by
      field_simp
    rw [h₁, ← h₂]
    exact mul_lt_mul_of_pos_right (hlow.trans_le hω) (by positivity)
  have hK : 1 < kOf φ (restr (pStop ω φ) ω) := by exact_mod_cast (one_le_k i hL).trans_lt hki
  obtain ⟨j, hj⟩ := exists_eq_kOf φ hK
  have hmm : ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 ≤
      treeDepth fun y => (φ j).Eval (fill (restr (pStop ω φ) ω) y) := by
    rw [hj]
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hki)
  by_cases hB : stop ω (φ j) ≤ thr m L i
  · -- "`q(Ψ) ≤ α_{i+1}`": `B_i` holds
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hB, ?_⟩⟩))
    exact hmm.trans (treeDepth_le_of_refines (fun y => (φ j).Eval y)
      (restr_refines (pStop_le_stop φ ω j) ω))
  · -- "`α_{i+j+1} < q(Ψ) ≤ α_{i+j+2}` for some `j`": `C_{i,j}` holds
    rw [not_le] at hB
    have hex' : ∃ N : ℕ, stop ω (φ j) ≤ thr m L N := exists_le_thr m hL₀ (stop_le_one ω (φ j))
    set N := Nat.find hex' with hNdef
    have hN : stop ω (φ j) ≤ thr m L N := Nat.find_spec hex'
    have hNi : i + 1 ≤ N := by
      by_contra h
      rw [not_le, Nat.lt_succ_iff] at h
      exact absurd (hN.trans (thr_mono m hL₀ (by exact_mod_cast h))) (not_le.mpr hB)
    have hNlow : thr m L ((N : ℝ) - 1) < stop ω (φ j) := by
      have h := Nat.find_min hex' (Nat.sub_lt (by omega) one_pos)
      rw [not_le, ← hNdef, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
      exact h
    have hcast : ((i : ℝ) + ((N - (i + 1) : ℕ) : ℝ)) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hNi]
      push_cast
      ring
    refine Or.inr (Set.mem_iUnion.mpr ⟨(i, N - (i + 1)), Set.mem_iUnion.mpr ⟨j, ?_, ?_, ?_⟩⟩)
    · simp only
      rw [hcast]
      exact hNlow
    · simp only
      rw [hcast, sub_add_cancel]
      exact hN
    · exact hmm.trans (treeDepth_le_of_refines (fun y => (φ j).Eval y) (restr_refines hi ω))

/-- The induction hypothesis at the time `e^x/(44^{m+1} L^m)`, that is at `e^{-x/m}·L` in place of
`L`; it uses `m·e^{-x/m} ≥ m - x` ("using `e^{1/(d−1)} ≥ d/(d−1)`" and "`e^{−i/(d−1)} ≥
1 − i/(d−1)`"). -/
theorem tail_at {m : ℕ} (hm : 1 ≤ m) (ih : TailBound n m) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) (hdep : (WideFormula.gate c ι φ).depth ≤ m + 1) (x : ℝ) {L : ℝ}
    (hL : 0 < L) :
    law n {ω | stop ω (.gate c ι φ) ≤ thr m L x} ≤
      ENNReal.ofReal ((WideFormula.gate c ι φ).size * tailConst ^ m *
        Real.exp (-(Real.exp (-2) * (m - x) * L))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := ih c ι φ hdep (Real.exp (-x / m) * L)
  have hthr : 1 / (44 ^ (m + 1) * (Real.exp (-x / m) * L) ^ m) = thr m L x := by
    have hx : (m : ℝ) * (-x / m) = -x := by field_simp
    rw [mul_pow, ← Real.exp_natCast_mul, hx, Real.exp_neg, thr]
    field_simp
  rw [hthr] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg]
  have hs : (0 : ℝ) ≤ (WideFormula.gate c ι φ).size * tailConst ^ m :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg tailConst_pos.le m)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs
  have h₁ : m - x ≤ m * Real.exp (-x / m) := by
    have h₂ := Real.add_one_le_exp (-x / m)
    have h₃ : (m : ℝ) * (-x / m + 1) = m - x := by
      field_simp
      ring
    nlinarith
  have he : 0 ≤ Real.exp (-2) * L := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h₁ he]

/-- An input in the event `A`: a literal has `q = 1 > α_0`. -/
theorem child_le {m : ℕ} (hm : 1 ≤ m) (ih : TailBound n m) (Ψ : WideFormula n)
    (hΨ : Ψ.depth ≤ m + 1) (x : ℝ) {L : ℝ} (hL : 0 < L) (hx : thr m L x < 1) :
    law n {ω | stop ω Ψ ≤ thr m L x} ≤
      ENNReal.ofReal (Ψ.size * tailConst ^ m * Real.exp (-(Real.exp (-2) * (m - x) * L))) := by
  cases Ψ with
  | leaf s =>
    refine law_le_of_forall_notMem (fun ω hω => ?_) _
    rw [Set.mem_ofPred_eq, stop_leaf] at hω
    exact absurd hω (not_le.mpr hx)
  | gate c ι φ => exact tail_at hm ih c φ hΨ x hL

/-- An input in the event `B_i`, by Lemma 9 at `α = 1` and the induction hypothesis. -/
theorem child_B {m : ℕ} (hm : 1 ≤ m) (ih : TailBound n m) (Ψ : WideFormula n)
    (hΨ : Ψ.depth ≤ m + 1) (x : ℝ) {L : ℝ} (hL : 0 < L) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    law n {ω | stop ω Ψ ≤ thr m L x ∧
        ℓ ≤ treeDepth fun y => Ψ.Eval (fill (restr (stop ω Ψ) ω) y)} ≤
      ENNReal.ofReal (Real.exp (-ℓ) *
        (Ψ.size * tailConst ^ m * Real.exp (-(Real.exp (-2) * (m - x) * L)))) := by
  cases Ψ with
  | leaf s =>
    refine law_le_of_forall_notMem (fun ω hω => ?_) _
    obtain ⟨-, h⟩ := hω
    exact absurd ((treeDepth_leaf s _).trans_lt (by omega)) (not_lt.mpr h)
  | gate c ι φ =>
    refine (lemma9_stop c φ _ ℓ).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (tail_at hm ih c φ hΨ x hL) zero_le

/-- An input in the event `C_{i,j}`, by Lemma 9 and the induction hypothesis. -/
theorem child_C {m : ℕ} (hm : 1 ≤ m) (ih : TailBound n m) (Ψ : WideFormula n)
    (hΨ : Ψ.depth ≤ m + 1) (x : ℝ) {L a t : ℝ} (hL : 0 < L) (ha : 0 < a) (ht₀ : 0 ≤ t)
    (hta : t ≤ a) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    law n {ω | a < stop ω Ψ ∧ stop ω Ψ ≤ thr m L x ∧
        ℓ ≤ treeDepth fun y => Ψ.Eval (fill (restr t ω) y)} ≤
      ENNReal.ofReal ((t / (Real.exp 1 * a)) ^ ℓ *
        (Ψ.size * tailConst ^ m * Real.exp (-(Real.exp (-2) * (m - x) * L)))) := by
  cases Ψ with
  | leaf s =>
    refine law_le_of_forall_notMem (fun ω hω => ?_) _
    obtain ⟨-, -, h⟩ := hω
    exact absurd ((treeDepth_leaf s _).trans_lt (by omega)) (not_lt.mpr h)
  | gate c ι φ =>
    refine (lemma9_window c φ ha ht₀ hta _ ℓ).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (tail_at hm ih c φ hΨ x hL) zero_le

/-- The bound on `P[B_i]`: "`≤ 1/exp(e^{i−1} − (i+1)e^{−2}) · |Φ| C^{d−1}/exp(e^{−2} dℓ^{1/d})`",
which "uses the assumption `ℓ^{1/d} ≥ 1` as well as the nonnegativity of `e^{i−1} − (i+1)e^{−2}`".
-/
theorem bound_B {m i : ℕ} {ℓ L : ℝ} (hL : 1 ≤ L) (hℓ : Real.exp ((i : ℝ) - 1) * L ≤ ℓ) :
    Real.exp (-ℓ) * Real.exp (-(Real.exp (-2) * (m - i) * L)) ≤
      Real.exp (-(Real.exp (-2) * (m + 1) * L)) * bTerm i := by
  unfold bTerm
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb := exponent_b i
  have hcoef : 0 ≤ Real.exp ((i : ℝ) - 1) - (i + 1) * Real.exp (-2) :=
    le_trans (by positivity) hb
  have h₁ := mul_le_mul_of_nonneg_left hL hcoef
  nlinarith

/-- The bound on `P[C_{i,j}]`: "`≤ 1/exp((j+1)e^{i−1} − (i+j+2)e^{−2}) · |Φ| C^{d−1}/
exp(e^{−2} dℓ^{1/d})`". -/
theorem bound_C {m i j : ℕ} {ℓ : ℕ} {L : ℝ} (hL : 1 ≤ L) (hℓ : Real.exp ((i : ℝ) - 1) * L ≤ ℓ) :
    Real.exp (-((j : ℝ) + 1)) ^ ℓ * Real.exp (-(Real.exp (-2) * (m - (i + j + 1)) * L)) ≤
      Real.exp (-(Real.exp (-2) * (m + 1) * L)) * cTerm i j := by
  unfold cTerm
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc := exponent_c i j
  have hcoef : 0 ≤ (j + 1) * Real.exp ((i : ℝ) - 1) - (i + j + 2) * Real.exp (-2) :=
    le_trans (by positivity) hc
  have h₁ := mul_le_mul_of_nonneg_left hL hcoef
  have h₂ : ((j : ℝ) + 1) * (Real.exp ((i : ℝ) - 1) * L) ≤ ((j : ℝ) + 1) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  nlinarith

/-- `α_{i+1}/(e·α_{i+j+1}) = e^{-(j+1)}`. -/
theorem thr_ratio (m : ℕ) {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    thr m L i / (Real.exp 1 * thr m L ((i : ℝ) + j)) = Real.exp (-((j : ℝ) + 1)) := by
  have h : Real.exp (-((j : ℝ) + 1)) * (Real.exp 1 * Real.exp ((i : ℝ) + j)) = Real.exp i := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hA : (0 : ℝ) < 44 ^ (m + 1) * L ^ m := by positivity
  have hne : Real.exp 1 * thr m L ((i : ℝ) + j) ≠ 0 :=
    (mul_pos (Real.exp_pos 1) (thr_pos m hL _)).ne'
  rw [div_eq_iff hne]
  unfold thr
  rw [← h]
  ring

theorem ofReal_tsum_mul {α : Type} {f : α → ℝ} (h₀ : ∀ p, 0 ≤ f p) (hf : Summable f) {a : ℝ}
    (ha : 0 ≤ a) : ∑' p, ENNReal.ofReal (a * f p) = ENNReal.ofReal (a * ∑' p, f p) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg ha (h₀ p)) (hf.mul_left a),
    tsum_mul_left]

/-- "We finish the proof by taking a union bound": `P[A] + Σ_i P[B_i] + Σ_{i,j} P[C_{i,j}]`. -/
theorem union_bound {Q A : Set (Fin n → Bool × ℝ)} {B : ℕ → Set (Fin n → Bool × ℝ)}
    {C : ℕ × ℕ → Set (Fin n → Bool × ℝ)} (hQ : Q ⊆ A ∪ (⋃ i, B i) ∪ ⋃ p, C p) {a : ℝ} (ha : 0 ≤ a)
    (hA : law n A ≤ ENNReal.ofReal a) (hB : ∀ i, law n (B i) ≤ ENNReal.ofReal (a * bTerm i))
    (hC : ∀ p : ℕ × ℕ, law n (C p) ≤ ENNReal.ofReal (a * cTerm p.1 p.2)) :
    law n Q ≤ ENNReal.ofReal (a * tailConst) := by
  have hsumB := ofReal_tsum_mul (fun i => (bTerm_pos i).le) summable_bTerm ha
  have hsumC := ofReal_tsum_mul (fun p : ℕ × ℕ => (cTerm_pos p.1 p.2).le) summable_cTerm ha
  have hB₀ : 0 ≤ ∑' i, bTerm i := tsum_nonneg fun i => (bTerm_pos i).le
  have hC₀ : 0 ≤ ∑' p : ℕ × ℕ, cTerm p.1 p.2 := tsum_nonneg fun p => (cTerm_pos p.1 p.2).le
  calc law n Q ≤ law n (A ∪ (⋃ i, B i) ∪ ⋃ p, C p) := measure_mono hQ
    _ ≤ law n A + ∑' i, law n (B i) + ∑' p, law n (C p) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_le _))) (measure_iUnion_le _))
    _ ≤ ENNReal.ofReal a + ∑' i, ENNReal.ofReal (a * bTerm i) +
          ∑' p : ℕ × ℕ, ENNReal.ofReal (a * cTerm p.1 p.2) :=
        add_le_add (add_le_add hA (tsum_le_tsum fun i => hB i)) (tsum_le_tsum fun p => hC p)
    _ = ENNReal.ofReal (a * tailConst) := by
        rw [hsumB, hsumC, ← ENNReal.ofReal_add ha (mul_nonneg ha hB₀),
          ← ENNReal.ofReal_add (add_nonneg ha (mul_nonneg ha hB₀)) (mul_nonneg ha hC₀), tailConst]
        congr 1
        ring

/-- **Theorem 10**, the induction step: "For the induction step, let `d ≥ 2` and assume the theorem
holds for `d − 1`." -/
theorem tailBound_succ {m : ℕ} (hm : 1 ≤ m) (ih : TailBound n m) : TailBound n (m + 1) := by
  intro c ι _ φ hdep L
  have hsize := one_le_size_gate c φ
  rcases lt_or_ge L (Real.exp 1) with hLe | hLe
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (one_le_tail_rhs hsize hLe))
  have hL₀ : 0 < L := (Real.exp_pos 1).trans_le hLe
  have hL₁ : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hchild (j : ι) : (φ j).depth ≤ m + 1 := depth_child_le c φ hdep j
  have hC := tailConst_pos
  set S : ℝ := ∑ j, ((φ j).size : ℝ) with hSdef
  have hS₀ : 0 ≤ S := by positivity
  set E : ℝ := Real.exp (-(Real.exp (-2) * (m + 1) * L)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  set a : ℝ := S * tailConst ^ m * E with hadef
  have ha : 0 ≤ a := by positivity
  clear_value a E S
  have hℓ (i : ℕ) : 2 ≤ ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 := by
    have := Nat.le_floor (n := 1) (by simpa using one_le_k i hLe)
    omega
  have hℓ' (i : ℕ) :
      Real.exp ((i : ℝ) - 1) * L ≤ ((⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  -- "We first bound the probability of `A`"
  have hthr₁ : thr m L (-1) < 1 := by
    rw [thr, div_lt_one (by positivity)]
    calc Real.exp (-1) < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by norm_num)
      _ ≤ 44 ^ (m + 1) * L ^ m :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL₁)
  have hA : law n (eventA m L φ) ≤ ENNReal.ofReal a := by
    have hsub : eventA m L φ ⊆ ⋃ j, {ω | stop ω (φ j) ≤ thr m L (-1)} := by
      intro ω hω
      change Finset.univ.fold min 1 (fun j => stop ω (φ j)) ≤ thr m L (-1) at hω
      rcases (Finset.fold_min_le _).mp hω with h | ⟨j, -, hj⟩
      · exact absurd h (not_le.mpr hthr₁)
      · exact Set.mem_iUnion.mpr ⟨j, hj⟩
    calc law n (eventA m L φ) ≤ law n (⋃ j, {ω | stop ω (φ j) ≤ thr m L (-1)}) :=
          measure_mono hsub
      _ ≤ ∑ j, law n {ω | stop ω (φ j) ≤ thr m L (-1)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, ENNReal.ofReal ((φ j).size * (tailConst ^ m * E)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := child_le hm ih (φ j) (hchild j) (-1) hL₀ hthr₁
          rw [show (m : ℝ) - -1 = m + 1 by ring] at h
          refine h.trans_eq ?_
          rw [hEdef, mul_assoc]
      _ = ENNReal.ofReal a := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul]
          congr 1
          rw [hadef, hSdef]
          ring
  -- "We next bound the probability of `B_i`"
  have hB (i : ℕ) : law n (eventB m L φ i) ≤ ENNReal.ofReal (a * bTerm i) := by
    calc law n (eventB m L φ i)
        ≤ ∑ j, law n {ω | stop ω (φ j) ≤ thr m L i ∧ ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 ≤
            treeDepth fun y => (φ j).Eval (fill (restr (stop ω (φ j)) ω) y)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, ENNReal.ofReal ((φ j).size * (tailConst ^ m * (E * bTerm i))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (child_B hm ih (φ j) (hchild j) i hL₀ (hℓ i)).trans (ENNReal.ofReal_le_ofReal ?_)
          have hb := bound_B (m := m) hL₁ (hℓ' i)
          rw [← hEdef] at hb
          have hs : (0 : ℝ) ≤ (φ j).size * tailConst ^ m := by positivity
          calc _ = (φ j).size * tailConst ^ m *
                (Real.exp (-((⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 : ℕ) : ℝ)) *
                  Real.exp (-(Real.exp (-2) * (m - i) * L))) := by ring
            _ ≤ (φ j).size * tailConst ^ m * (E * bTerm i) := mul_le_mul_of_nonneg_left hb hs
            _ = _ := by ring
      _ = ENNReal.ofReal (a * bTerm i) := by
          have := bTerm_pos i
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul]
          congr 1
          rw [hadef, hSdef]
          ring
  -- "Finally, we bound the probability of `C_{i,j}`"
  have hCb (p : ℕ × ℕ) : law n (eventC m L φ p.1 p.2) ≤ ENNReal.ofReal (a * cTerm p.1 p.2) := by
    obtain ⟨i, j⟩ := p
    have hta : thr m L i ≤ thr m L ((i : ℝ) + j) := thr_mono m hL₀ (by simp)
    calc law n (eventC m L φ i j)
        ≤ ∑ j', law n {ω | thr m L ((i : ℝ) + j) < stop ω (φ j') ∧
            stop ω (φ j') ≤ thr m L ((i : ℝ) + j + 1) ∧
            ⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1 ≤
              treeDepth fun y => (φ j').Eval (fill (restr (thr m L i) ω) y)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j', ENNReal.ofReal ((φ j').size * (tailConst ^ m * (E * cTerm i j))) := by
          refine Finset.sum_le_sum fun j' _ => ?_
          refine (child_C hm ih (φ j') (hchild j') ((i : ℝ) + j + 1) hL₀ (thr_pos m hL₀ _)
            (thr_pos m hL₀ _).le hta (hℓ i)).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [thr_ratio m hL₀]
          have hb := bound_C (m := m) (j := j) hL₁ (hℓ' i)
          rw [← hEdef] at hb
          have hs : (0 : ℝ) ≤ (φ j').size * tailConst ^ m := by positivity
          calc _ = (φ j').size * tailConst ^ m *
                (Real.exp (-((j : ℝ) + 1)) ^ (⌊Real.exp ((i : ℝ) - 1) * L⌋₊ + 1) *
                  Real.exp (-(Real.exp (-2) * (m - (i + j + 1)) * L))) := by ring
            _ ≤ (φ j').size * tailConst ^ m * (E * cTerm i j) := mul_le_mul_of_nonneg_left hb hs
            _ = _ := by ring
      _ = ENNReal.ofReal (a * cTerm i j) := by
          have := cTerm_pos i j
          rw [← ENNReal.ofReal_sum_of_nonneg fun j' _ => by positivity, ← Finset.sum_mul]
          congr 1
          rw [hadef, hSdef]
          ring
  -- "We finish the proof by taking a union bound"
  refine (union_bound (fun ω hω => tail_cover m c φ hLe hω) ha hA hB hCb).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hS : S ≤ (WideFormula.gate c ι φ).size := by
    rw [size_gate, hSdef]
    push_cast
    linarith
  rw [div_eq_mul_inv, ← Real.exp_neg, hadef]
  push_cast
  rw [← hEdef]
  calc S * tailConst ^ m * E * tailConst = S * tailConst ^ (m + 1) * E := by ring
    _ ≤ (WideFormula.gate c ι φ).size * tailConst ^ (m + 1) * E := by gcongr

/-- **Theorem 10** (Rossman), "more precisely", with `ℓ = L^d` and `44` in place of `14`. -/
theorem tailBound {d : ℕ} (hd : 1 ≤ d) : TailBound n d := by
  induction d, hd using Nat.le_induction with
  | base => exact tailBound_one
  | succ m hm ih => exact tailBound_succ hm ih

end Rossman

end TrulyConcurrentDebate
