module

public import TrulyConcurrentDebate.Hoeffding
public import TrulyConcurrentDebate.Minimax
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Matrix games

`val(W)` at the start of §3, its basic properties, Lemma 3.2, and the step of Appendix B in which
a public lottery is replaced by the sum of two residues.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-- "For a payoff matrix `W` with finite nonempty row and column sets `A, C` write
`val(W) = max_{μ ∈ Δ(A)} min_{b ∈ C} 𝔼_{a∼μ} W_{ab}`." -/
noncomputable def matrixValue {A C : Type*} (W : A → C → ℝ) : ℝ :=
  ⨆ μ : PMF A, ⨅ b, expect μ fun a => W a b

variable {A C : Type*} [Finite A] [Finite C] [Nonempty A] [Nonempty C]

/-- Both players have an optimal mixture. -/
theorem exists_optimal (W : A → C → ℝ) :
    ∃ (μ : PMF A) (ν : PMF C), (∀ b, matrixValue W ≤ expect μ fun a => W a b) ∧
      ∀ a, expect ν (W a) ≤ matrixValue W := by
  obtain ⟨μ, ν, hμ, hν⟩ := exists_saddle W
  set v := expect μ fun a => expect ν (W a)
  have h₁ (b : C) : v ≤ expect μ fun a => W a b := by simpa using hν (PMF.pure b)
  have h₂ (a : A) : expect ν (W a) ≤ v := by simpa using hμ (PMF.pure a)
  have hle (μ' : PMF A) : ⨅ b, expect μ' (fun a => W a b) ≤ v := by
    refine (le_expect ν fun b => ciInf_le (Set.finite_range _).bddBelow b).trans ?_
    rw [← expect_comm]
    exact expect_le μ' h₂
  have hval : matrixValue W = v := by
    have : Nonempty (PMF A) := ⟨μ⟩
    exact le_antisymm (ciSup_le hle) ((le_ciInf h₁).trans
      (le_ciSup (f := fun μ' : PMF A => ⨅ b, expect μ' fun a => W a b)
        ⟨v, by rintro _ ⟨μ', rfl⟩; exact hle μ'⟩ μ))
  exact ⟨μ, ν, fun b => hval ▸ h₁ b, fun a => hval ▸ h₂ a⟩

/-- A mixture of rows gives a lower bound on the value. -/
theorem le_matrixValue {W : A → C → ℝ} {v : ℝ} (μ : PMF A)
    (h : ∀ b, v ≤ expect μ fun a => W a b) : v ≤ matrixValue W := by
  obtain ⟨-, ν, -, hν⟩ := exists_optimal W
  refine (le_expect ν h).trans ?_
  rw [← expect_comm]
  exact expect_le μ hν

/-- A mixture of columns gives an upper bound on the value. -/
theorem matrixValue_le {W : A → C → ℝ} {v : ℝ} (ν : PMF C) (h : ∀ a, expect ν (W a) ≤ v) :
    matrixValue W ≤ v := by
  obtain ⟨μ, -, hμ, -⟩ := exists_optimal W
  refine (le_expect ν hμ).trans ?_
  rw [← expect_comm]
  exact expect_le μ h

theorem matrixValue_le_add {W W' : A → C → ℝ} {δ : ℝ} (h : ∀ a b, W a b ≤ W' a b + δ) :
    matrixValue W ≤ matrixValue W' + δ := by
  obtain ⟨-, ν, -, hν⟩ := exists_optimal W'
  refine matrixValue_le ν fun a => ?_
  refine (expect_mono ν (h a)).trans ?_
  rw [expect_add, expect_const]
  exact add_le_add_left (hν a) δ

/-- "Both `val` and `U` are 1-Lipschitz for the largest entrywise error." This is the case of
`val`. -/
theorem abs_matrixValue_sub_le {W W' : A → C → ℝ} {δ : ℝ} (h : ∀ a b, |W a b - W' a b| ≤ δ) :
    |matrixValue W - matrixValue W'| ≤ δ := by
  have h₁ := matrixValue_le_add fun a b => (sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2)
  have h₂ : matrixValue W' ≤ matrixValue W + δ :=
    matrixValue_le_add fun a b => by linarith [(abs_le.mp (h a b)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem matrixValue_nonneg {W : A → C → ℝ} (h : ∀ a b, 0 ≤ W a b) : 0 ≤ matrixValue W :=
  le_matrixValue (PMF.pure (Classical.arbitrary A)) fun b => le_expect _ fun a => h a b

theorem matrixValue_le_one {W : A → C → ℝ} (h : ∀ a b, W a b ≤ 1) : matrixValue W ≤ 1 :=
  matrixValue_le (PMF.pure (Classical.arbitrary C)) fun a => expect_le _ fun b => h a b

/-- "Swap the advocates and complement the terminal score. By minimax this gives value" one minus
the original. -/
theorem matrixValue_dual (W : A → C → ℝ) :
    matrixValue (fun b a => 1 - W a b) = 1 - matrixValue W := by
  obtain ⟨μ, ν, hμ, hν⟩ := exists_optimal W
  refine le_antisymm (matrixValue_le μ fun b => ?_) (le_matrixValue ν fun a => ?_)
  · rw [expect_const_sub]
    linarith [hμ b]
  · rw [expect_const_sub]
    linarith [hν a]

theorem matrixValue_const (c : ℝ) : matrixValue (fun (_ : A) (_ : C) => c) = c :=
  le_antisymm (matrixValue_le (PMF.pure (Classical.arbitrary C)) fun _ => (expect_const _ c).le)
    (le_matrixValue (PMF.pure (Classical.arbitrary A)) fun _ => (expect_const _ c).ge)

/-! ### Lemma 3.2 -/

/-- `U(W) = max_{(a₁,…,a_s) ∈ A^s} min_{b ∈ C} (1/s) ∑ⱼ W_{aⱼ b}`. -/
noncomputable def listValue (s : ℕ) (W : A → C → ℝ) : ℝ :=
  ⨆ a : Fin s → A, ⨅ b, (∑ j, W (a j) b) / s

omit [Finite C] [Nonempty A] [Nonempty C] in
theorem le_listValue (s : ℕ) (W : A → C → ℝ) (a : Fin s → A) :
    ⨅ b, (∑ j, W (a j) b) / s ≤ listValue s W :=
  le_ciSup (f := fun a : Fin s → A => ⨅ b, (∑ j, W (a j) b) / s) (Set.finite_range _).bddAbove a

/-- "Every list, sampled uniformly with multiplicity, defines a mixed strategy." -/
theorem listValue_le {s : ℕ} (hs : 0 < s) (W : A → C → ℝ) : listValue s W ≤ matrixValue W := by
  have : NeZero s := ⟨hs.ne'⟩
  refine ciSup_le fun a => le_matrixValue ((uniform (Fin s)).map a) fun b => ?_
  rw [expect_map, expect_uniform, Fintype.card_fin]
  exact ciInf_le (Set.finite_range fun b => (∑ j, W (a j) b) / (s : ℝ)).bddBelow b

/-- The list length `s = ⌈((B+1) ln 2 + 1) / (2η²)⌉` of Lemma 3.2. -/
noncomputable def listLength (B : ℕ) (η : ℝ) : ℕ := ⌈((B + 1) * log 2 + 1) / (2 * η ^ 2)⌉₊

theorem listLength_pos (B : ℕ) {η : ℝ} (hη : 0 < η) : 0 < listLength B η :=
  Nat.ceil_pos.mpr (by positivity)

theorem log_two_pow_le_listLength (B : ℕ) {η : ℝ} (hη : 0 < η) :
    log ((2 : ℝ) ^ (B + 1)) ≤ 2 * listLength B η * η ^ 2 := by
  have h := Nat.le_ceil (((B + 1) * log 2 + 1) / (2 * η ^ 2))
  rw [div_le_iff₀ (by positivity)] at h
  rw [log_pow]
  push_cast
  rw [listLength]
  linarith

/-- A list of `s` rows that guarantees the value up to `η` against every column. -/
theorem exists_rows {W : A → C → ℝ} (h₀ : ∀ a b, 0 ≤ W a b) (h₁ : ∀ a b, W a b ≤ 1)
    {B : ℕ} (hC : Nat.card C ≤ 2 ^ (B + 1)) {η : ℝ} (hη : 0 < η) :
    ∃ a : Fin (listLength B η) → A, ∀ b,
      matrixValue W - η ≤ (∑ j, W (a j) b) / listLength B η := by
  have := Fintype.ofFinite C
  obtain ⟨μ, -, hμ, -⟩ := exists_optimal W
  obtain ⟨a, ha⟩ := exists_list μ (g := fun b a => W a b) (fun b a => h₀ a b) (fun b a => h₁ a b)
    hη (listLength_pos B hη) (le_trans (log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
      (by rw [← Nat.card_eq_fintype_card]; exact_mod_cast hC)) (log_two_pow_le_listLength B hη))
  exact ⟨a, fun b => (sub_le_sub_right (hμ b) η).trans (ha b)⟩

/-- Some column holds a list of rows down to the value. -/
theorem exists_column_le {s : ℕ} (hs : 0 < s) (W : A → C → ℝ) (a : Fin s → A) :
    ∃ b, (∑ j, W (a j) b) / s ≤ matrixValue W := by
  obtain ⟨b, hb⟩ := Finite.exists_min fun b => (∑ j, W (a j) b) / (s : ℝ)
  exact ⟨b, (le_ciInf hb).trans ((le_listValue s W a).trans (listValue_le hs W))⟩

/-- **Lemma 3.2** (one simultaneous move). If `W` has entries in `[0,1]` and at most `2^(B+1)`
columns then `val(W) − η ≤ U(W) ≤ val(W)` for lists of length `s = ⌈((B+1) ln 2 + 1)/(2η²)⌉`. -/
theorem one_simultaneous_move {W : A → C → ℝ} (h₀ : ∀ a b, 0 ≤ W a b) (h₁ : ∀ a b, W a b ≤ 1)
    {B : ℕ} (hC : Nat.card C ≤ 2 ^ (B + 1)) {η : ℝ} (hη : 0 < η) :
    matrixValue W - η ≤ listValue (listLength B η) W ∧
      listValue (listLength B η) W ≤ matrixValue W := by
  obtain ⟨a, ha⟩ := exists_rows h₀ h₁ hC hη
  exact ⟨(le_ciInf ha).trans (le_listValue _ W a), listValue_le (listLength_pos B hη) W⟩

/-! ### Simulating a uniform draw by two residues -/

/-- "Append a residue modulo `K` to each advocate's action. Their sum indexes the list for that
action pair." The value is that of the averaged matrix. -/
theorem matrixValue_residues {K : ℕ} [NeZero K] (W : A → C → Fin K → ℝ) :
    matrixValue (fun (x : A × Fin K) (y : C × Fin K) => W x.1 y.1 (x.2 + y.2)) =
      matrixValue fun a b => (∑ i, W a b i) / K := by
  obtain ⟨μ, ν, hμ, hν⟩ := exists_optimal fun a b => (∑ i, W a b i) / (K : ℝ)
  refine le_antisymm
    (matrixValue_le (ν.bind fun b => (uniform (Fin K)).map (Prod.mk b)) fun x => ?_)
    (le_matrixValue (μ.bind fun a => (uniform (Fin K)).map (Prod.mk a)) fun y => ?_)
  · refine le_trans (le_of_eq ?_) (hν x.1)
    rw [expect_bind]
    refine congrArg (expect ν) (funext fun b => ?_)
    rw [expect_map, expect_uniform, Fintype.card_fin]
    exact congrArg (· / (K : ℝ)) (Equiv.sum_comp (Equiv.addLeft x.2) (W x.1 b))
  · refine le_trans (hμ y.1) (le_of_eq ?_)
    rw [expect_bind]
    refine congrArg (expect μ) (funext fun a => ?_)
    rw [expect_map, expect_uniform, Fintype.card_fin]
    exact congrArg (· / (K : ℝ)) (Equiv.sum_comp (Equiv.addRight y.2) (W a y.1)).symm

end TrulyConcurrentDebate
