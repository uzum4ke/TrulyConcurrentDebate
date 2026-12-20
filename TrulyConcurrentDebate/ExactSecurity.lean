module

public import TrulyConcurrentDebate.Learning
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact directional security in a fixed game

The last part of §9. If `V = f` on every record then, in a fixed game, small average regrets make
the error of paired sampling small. The bound is `√(m_* (R_+ + R_−))` with
`m_* = min(|P_+|, |P_−|)`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

section Matrix

variable {A B : Type*} [Fintype A] [Fintype B] {w : A → B → ℝ}

/-- "Summing over `p_i q_j > 0` gives `∑_{ij} π_{ij}² / (p_i q_j) ≤ m_*`, since `π_{ij} ≤ q_j`
bounds each row sum by one." Terms with `p_i q_j = 0` are zero in Lean. -/
theorem sum_sq_div_le_card (hw : ∀ i j, 0 ≤ w i j) :
    ∑ i, ∑ j, w i j ^ 2 / ((∑ j', w i j') * ∑ i', w i' j) ≤ Fintype.card A := by
  rw [← Finset.card_univ, ← mul_one (Finset.card _ : ℝ), ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  have h (j : B) : w i j ^ 2 / ((∑ j', w i j') * ∑ i', w i' j) ≤ w i j / ∑ j', w i j' := by
    rcases (hw i j).eq_or_lt with h | h
    · simp [← h]
    · have hp : w i j ≤ ∑ j', w i j' :=
        Finset.single_le_sum (fun j' _ => hw i j') (Finset.mem_univ j)
      have hq : w i j ≤ ∑ i', w i' j :=
        Finset.single_le_sum (fun i' _ => hw i' j) (Finset.mem_univ i)
      have hp' := h.trans_le hp
      rw [div_le_div_iff₀ (mul_pos hp' (h.trans_le hq)) hp']
      nlinarith [mul_le_mul_of_nonneg_left hq (mul_pos h hp').le]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- The displayed inequality for a matrix of weights, by Cauchy–Schwarz. -/
theorem sq_sum_mul_le (hw : ∀ i j, 0 ≤ w i j) {d : A → B → ℝ} (h₀ : ∀ i j, 0 ≤ d i j)
    (h₁ : ∀ i j, d i j ≤ 1) :
    (∑ i, ∑ j, w i j * d i j) ^ 2 ≤ (min (Fintype.card A) (Fintype.card B) : ℕ) *
      ∑ i, ∑ j, (∑ j', w i j') * (∑ i', w i' j) * d i j := by
  have hp (i : A) : 0 ≤ ∑ j', w i j' := Finset.sum_nonneg fun _ _ => hw _ _
  have hq (j : B) : 0 ≤ ∑ i', w i' j := Finset.sum_nonneg fun _ _ => hw _ _
  have hcard : ∑ i, ∑ j, w i j ^ 2 / ((∑ j', w i j') * ∑ i', w i' j) ≤
      (min (Fintype.card A) (Fintype.card B) : ℕ) := by
    rw [Nat.cast_min]
    refine le_min (sum_sq_div_le_card hw) ?_
    rw [Finset.sum_comm]
    simpa only [mul_comm] using sum_sq_div_le_card (w := fun j i => w i j) fun j i => hw i j
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (A × B))
    (r := fun x => w x.1 x.2 * d x.1 x.2)
    (f := fun x => w x.1 x.2 ^ 2 / ((∑ j', w x.1 j') * ∑ i', w i' x.2))
    (g := fun x => (∑ j', w x.1 j') * (∑ i', w i' x.2) * d x.1 x.2 ^ 2)
    (fun x _ => div_nonneg (sq_nonneg _) (mul_nonneg (hp _) (hq _)))
    (fun x _ => mul_nonneg (mul_nonneg (hp _) (hq _)) (sq_nonneg _)) fun x _ => by
      rcases (hw x.1 x.2).eq_or_lt with h | h
      · simp [← h]
      · have hp' := h.trans_le
          (Finset.single_le_sum (fun j' _ => hw x.1 j') (Finset.mem_univ x.2))
        have hq' := h.trans_le
          (Finset.single_le_sum (fun i' _ => hw i' x.2) (Finset.mem_univ x.1))
        have := hp'.ne'
        have := hq'.ne'
        refine le_of_eq ?_
        field_simp
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans (mul_le_mul hcard ?_ ?_ (Nat.cast_nonneg _))
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith [h₀ i j, h₁ i j]) (mul_nonneg (hp i) (hq j))
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hq j)) (sq_nonneg _)

end Matrix

theorem toReal_eq_expect {A : Type*} [Finite A] [DecidableEq A] (μ : PMF A) (a : A) :
    (μ a).toReal = expect μ fun b => if b = a then 1 else 0 := by
  have := Fintype.ofFinite A
  simp [expect_eq_sum]

/-- "Let `p, q` be the marginal laws on the plan sets, `π` any coupling and `d_{ij}` the error
probability for plans `i, j`. Put `m_* = min(|P_+|, |P_−|)`. Then
`(∑_{ij} π_{ij} d_{ij})² ≤ m_* ∑_{ij} p_i q_j d_{ij}`." -/
theorem sq_expect_coupling_le {A B : Type*} [Finite A] [Finite B] (π : PMF (A × B))
    {d : A → B → ℝ} (h₀ : ∀ i j, 0 ≤ d i j) (h₁ : ∀ i j, d i j ≤ 1) :
    (expect π fun x => d x.1 x.2) ^ 2 ≤ (min (Nat.card A) (Nat.card B) : ℕ) *
      expect (π.map Prod.fst) fun i => expect (π.map Prod.snd) fun j => d i j := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have hfst (i : A) : (π.map Prod.fst i).toReal = ∑ j, (π (i, j)).toReal := by
    rw [toReal_eq_expect, expect_map, expect_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have hsnd (j : B) : (π.map Prod.snd j).toReal = ∑ i, (π (i, j)).toReal := by
    rw [toReal_eq_expect, expect_map, expect_eq_sum, Fintype.sum_prod_type]
    simp
  have h := sq_sum_mul_le (w := fun i j => (π (i, j)).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    h₀ h₁
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, expect_eq_sum, Fintype.sum_prod_type]
  refine h.trans_eq (congrArg _ ?_)
  rw [expect_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expect_eq_sum, hfst, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hsnd, mul_assoc]

namespace Protocol

variable {N : ℕ} {P : Protocol N} {f : Problem N}

/-- The error probability of a pair of mixed policies is the mean of that of their plans. -/
theorem abs_score_sub_bit (z : Word N) (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) (b : Bool) :
    |P.score z μ ν - bit b| =
      expect μ fun p => expect ν fun q => |P.entry z p q - bit b| := by
  have h₀ := P.score_nonneg z μ ν
  have h₁ := P.score_le_one z μ ν
  cases b
  · simp only [bit_false, sub_zero, abs_of_nonneg h₀, abs_of_nonneg (P.entry_nonneg z _ _)]
    exact P.score_eq_entry z μ ν
  · have h (p : P.Plan .pos) (q : P.Plan .neg) : |P.entry z p q - 1| = 1 - P.entry z p q := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (P.entry_le_one z p q))]
    simp only [bit_true, h, expect_const_sub]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁), P.score_eq_entry]

variable {H : ℕ} [NeZero H] (𝒟 : PMF f.promise) (u : Fin H → P.Policy f .pos)
  (v : Fin H → P.Policy f .neg)

/-- The joint law of the two plans under paired sampling. -/
noncomputable def coupling (z : f.promise) : PMF (P.Plan .pos × P.Plan .neg) :=
  (uniform (Fin H)).bind fun t => (u t z).bind fun p => (v t z).map (Prod.mk p)

theorem coupling_map_fst (z : f.promise) : (coupling u v z).map Prod.fst = average u z := by
  simp only [coupling, average, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun t => ?_)
  refine (congrArg (u t z).bind (funext fun p => ?_)).trans (PMF.bind_pure _)
  exact PMF.map_const _ p

theorem coupling_map_snd (z : f.promise) : (coupling u v z).map Prod.snd = average v z := by
  simp only [coupling, average, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun t => ?_)
  refine (congrArg (u t z).bind (funext fun p => ?_)).trans (PMF.bind_const _ _)
  exact PMF.map_id _

theorem abs_pairedScore_sub_bit (z : f.promise) :
    |pairedScore u v z - bit (f.decision z)| =
      expect (coupling u v z) fun x => |P.entry z x.1 x.2 - bit (f.decision z)| := by
  rw [coupling, expect_bind]
  have h (t : Fin H) : (expect ((u t z).bind fun p => (v t z).map (Prod.mk p)) fun x =>
      |P.entry z x.1 x.2 - bit (f.decision z)|) =
        |P.score z (u t z) (v t z) - bit (f.decision z)| := by
    rw [abs_score_sub_bit, expect_bind]
    exact congrArg (expect (u t z)) (funext fun p => expect_map _ _ _)
  simp only [h]
  have ha : pairedScore u v z = expect (uniform (Fin H)) fun t => P.score z (u t z) (v t z) := by
    rw [expect_uniform, Fintype.card_fin, pairedScore]
  cases f.decision z
  · simp only [bit_false, sub_zero, abs_of_nonneg (P.score_nonneg z _ _),
      abs_of_nonneg (pairedScore_nonneg u v z)]
    exact ha
  · have h (t : Fin H) : |P.score z (u t z) (v t z) - 1| = 1 - P.score z (u t z) (v t z) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (P.score_le_one z _ _))]
    simp only [bit_true, h, expect_const_sub, ← ha]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pairedScore_le_one u v z))]

/-- "Fix a game with `V(z) = f(z)` on every record." Then "averaging over records and using (9.2)
bounds the paired error by `√(m_* (R_+ + R_−))`". -/
theorem pairedError_le_sqrt (hV : ∀ z : f.promise, P.value z = bit (f.decision z)) :
    pairedError 𝒟 u v ≤ √((min (Nat.card (P.Plan .pos)) (Nat.card (P.Plan .neg)) : ℕ) *
      (meanRegret 𝒟 u v .pos + meanRegret 𝒟 u v .neg)) := by
  have hE : P.valueError 𝒟 = 0 := by simp [valueError, hV, expect]
  have h := (abs_le.mp (abs_error_sub_valueError_le 𝒟 u v)).2
  rw [hE, sub_zero] at h
  refine Real.le_sqrt_of_sq_le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  refine (sq_expect_le 𝒟 _).trans ?_
  rw [error, ← expect_const_mul]
  refine expect_mono 𝒟 fun z => ?_
  rw [abs_pairedScore_sub_bit, abs_score_sub_bit, ← coupling_map_fst u v, ← coupling_map_snd u v]
  refine sq_expect_coupling_le (coupling u v z)
    (d := fun p q => |P.entry z p q - bit (f.decision z)|) (fun _ _ => abs_nonneg _) fun p q => ?_
  have h₀ := P.entry_nonneg z p q
  have h₁ := P.entry_le_one z p q
  cases f.decision z <;> simp only [bit_true, bit_false] <;> rw [abs_le] <;> constructor <;>
    linarith

end Protocol

end TrulyConcurrentDebate
