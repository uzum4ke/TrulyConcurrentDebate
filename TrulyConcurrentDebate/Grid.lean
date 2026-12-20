module

public import TrulyConcurrentDebate.Alternating
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# The value on a grid

Lemma 3.3. The value of a public game without chance moves is close to a function on a fixed grid,
each of whose thresholds is an alternating formula of depth `2r + 1` and small bottom width.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-- "The sum of the `sL` bits must be at least `sk` for this column to meet the threshold.
Equivalently every subset `T` of `sL − sk + 1` positions contains a one." -/
theorem mul_le_sum_iff {s L k : ℕ} (hk : k ≤ L) {F : Fin s → ℕ} (hF : ∀ j, F j ≤ L) :
    k * s ≤ ∑ j, F j ↔ ∀ T : Finset (Fin s × Fin L), T.card = s * L - k * s + 1 →
      ∃ p ∈ T, p.2.val + 1 ≤ F p.1 := by
  classical
  set P : Finset (Fin s × Fin L) := Finset.univ.filter fun p => p.2.val + 1 ≤ F p.1 with hP
  have hcard : P.card = ∑ j, F j := by
    rw [hP, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun l : Fin L => l.val + 1 ≤ F j) =
        (Finset.univ : Finset (Fin (F j))).map (Fin.castLEEmb (hF j)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h => ⟨⟨l, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.isLt⟩
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcompl : Pᶜ.card = s * L - ∑ j, F j := by
    rw [Finset.card_compl, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hle : ∑ j, F j ≤ s * L := by
    simpa using Finset.sum_le_card_nsmul Finset.univ F L fun j _ => hF j
  have hks : k * s ≤ s * L := by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_right s hk
  constructor
  · intro h T hT
    by_contra! hne
    have : T ⊆ Pᶜ := fun p hp => by
      rw [Finset.mem_compl, hP, Finset.mem_filter]
      exact fun h' => absurd h'.2 (by have := hne p hp; omega)
    have := Finset.card_le_card this
    omega
  · intro h
    by_contra! hlt
    obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq
      (show s * L - k * s + 1 ≤ Pᶜ.card by omega)
    obtain ⟨p, hp, hpF⟩ := h T hTcard
    exact Finset.mem_compl.mp (hT hp) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpF⟩)

/-- A list that does well against every column bounds the value from below. -/
theorem le_matrixValue_of_list {A C : Type*} [Finite A] [Finite C] [Nonempty A] [Nonempty C]
    {s : ℕ} (hs : 0 < s) (W : A → C → ℝ) (a : Fin s → A) {v : ℝ}
    (h : ∀ c, v ≤ (∑ j, W (a j) c) / s) : v ≤ matrixValue W := by
  obtain ⟨c, hc⟩ := exists_column_le hs W a
  exact (h c).trans hc

namespace PublicDebate

/-! ### The rounded values -/

/-- "Define the rounded values `V̂_h` from the leaves up. Round terminal scores down to the grid. At
an internal history apply `U` to the rounded child values and again round down." The value is
stored as the integer `L V̂`. The last case is not used, since the game has no chance moves. -/
noncomputable def gridValue (s L : ℕ) : {r : ℕ} → (D : PublicDebate r) → (D.Path → ℝ) → ℕ
  | _, stop, σ => ⌊L * σ ()⌋₊
  | _, round A C next, σ => ⨆ a : Fin s → A, ⨅ c : C,
      (∑ j, gridValue s L (next (a j) c) fun h => σ ⟨a j, c, h⟩) / s
  | _, lottery _ _ _, _ => 0

theorem le_gridValue_round {s L r : ℕ} (hs : 0 < s) {A C : Type} [Finite A] [Nonempty A] [Finite C]
    [Nonempty C] (next : A → C → PublicDebate r) (σ : (round A C next).Path → ℝ) (k : ℕ) :
    k ≤ gridValue s L (round A C next) σ ↔ ∃ a : Fin s → A, ∀ c : C,
      k * s ≤ ∑ j, gridValue s L (next (a j) c) fun h => σ ⟨a j, c, h⟩ := by
  set F : (Fin s → A) → C → ℕ := fun a c =>
    (∑ j, gridValue s L (next (a j) c) fun h => σ ⟨a j, c, h⟩) / s with hF
  change k ≤ ⨆ a, ⨅ c, F a c ↔ _
  have h₁ : k ≤ ⨆ a, ⨅ c, F a c ↔ ∃ a, k ≤ ⨅ c, F a c := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => ⨅ c, F a c)
      exact ⟨a, h.trans_eq ha.symm⟩
    · rintro ⟨a, ha⟩
      exact ha.trans (le_ciSup (f := fun a => ⨅ c, F a c) (Set.finite_range _).bddAbove a)
  rw [h₁]
  refine exists_congr fun a => ?_
  rw [le_ciInf_iff (Set.finite_range _).bddBelow]
  exact forall_congr' fun c => Nat.le_div_iff_mul_le hs

/-- "Both `val` and `U` are 1-Lipschitz for the largest entrywise error. Thus the root error is at
most `rη + (r+1)/L`." Rounding only decreases the value. -/
theorem gridValue_approx {B L : ℕ} {η : ℝ} (hη : 0 < η) (hL : 0 < L) : {r : ℕ} →
    (D : PublicDebate r) → D.IsBasic → D.MenusLE (2 ^ (B + 1)) → {σ : D.Path → ℝ} →
      (∀ h, 0 ≤ σ h ∧ σ h ≤ 1) →
        (D.gridValue (listLength B η) L σ : ℝ) / L ≤ D.gameValue σ ∧
          D.gameValue σ ≤ D.gridValue (listLength B η) L σ / L + r * η + (r + 1) / L
  | r, stop, _, _, σ, hσ => by
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h₁ := Nat.floor_le (mul_nonneg hL'.le (hσ ()).1)
    have h₂ := Nat.lt_floor_add_one (L * σ ())
    change (⌊L * σ ()⌋₊ : ℝ) / L ≤ σ () ∧ σ () ≤ ⌊L * σ ()⌋₊ / L + r * η + (r + 1) / L
    constructor
    · rw [div_le_iff₀ hL']
      linarith
    · have h₃ : σ () ≤ (⌊L * σ ()⌋₊ + 1) / L := by
        rw [le_div_iff₀ hL']
        linarith
      have h₄ : 0 ≤ (r : ℝ) / L := by positivity
      have h₅ : 0 ≤ r * η := by positivity
      rw [add_div] at h₃ ⊢
      linarith
  | _, round (r := r) A C next, hD, hM, σ, hσ => by
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    set s := listLength B η with hs
    have hs₀ : 0 < s := listLength_pos B hη
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs₀
    have ih := fun a c => gridValue_approx (B := B) hη hL (next a c) (hD a c) (hM.2.2 a c)
      (σ := fun h => σ ⟨a, c, h⟩) fun h => hσ ⟨a, c, h⟩
    set V : A → C → ℝ := fun a c => (next a c).gameValue fun h => σ ⟨a, c, h⟩ with hV
    set F : A → C → ℕ := fun a c => (next a c).gridValue s L fun h => σ ⟨a, c, h⟩ with hF
    have hV₁ (a c) : V a c ≤ 1 := (gameValue_mem _ fun h => hσ ⟨a, c, h⟩).2
    obtain ⟨k, hk⟩ : ∃ k, k = (round A C next).gridValue s L σ := ⟨_, rfl⟩
    have hiff := le_gridValue_round (L := L) hs₀ next σ
    have hdiv (a : Fin s → A) (c : C) : (∑ j, (F (a j) c : ℝ) / L) / s =
        (∑ j, F (a j) c : ℕ) / (s * L) := by
      rw [← Finset.sum_div, div_div, mul_comm (L : ℝ)]
      push_cast
      rfl
    rw [← hk]
    change (k : ℝ) / L ≤ matrixValue V ∧ matrixValue V ≤ k / L + (r + 1 : ℕ) * η +
      ((r + 1 : ℕ) + 1) / L
    constructor
    · obtain ⟨a, ha⟩ := (hiff k).mp hk.le
      refine le_matrixValue_of_list hs₀ V a fun c => ?_
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => (ih (a j) c).1) hs'.le)
      rw [hdiv, div_le_div_iff₀ hL' (by positivity)]
      have : ((k * s : ℕ) : ℝ) ≤ (∑ j, F (a j) c : ℕ) := Nat.cast_le.mpr (ha c)
      push_cast at this ⊢
      nlinarith
    · obtain ⟨a, ha⟩ := exists_rows (W := fun a c => (F a c : ℝ) / L) (fun a c => by positivity)
        (fun a c => (ih a c).1.trans (hV₁ a c)) hM.2.1 hη
      have hk' : ¬ ∀ c, (k + 1) * s ≤ ∑ j, F (a j) c := fun h => by
        have := (hiff (k + 1)).mpr ⟨a, h⟩
        omega
      push Not at hk'
      obtain ⟨c, hc⟩ := hk'
      have h₁ := ha c
      rw [hdiv] at h₁
      have h₂ : ((∑ j, F (a j) c : ℕ) : ℝ) / (s * L) ≤ (k + 1) / L := by
        rw [div_le_div_iff₀ (by positivity) hL']
        have : ((∑ j, F (a j) c : ℕ) : ℝ) ≤ ((k + 1) * s : ℕ) := Nat.cast_le.mpr hc.le
        push_cast at this ⊢
        nlinarith
      have h₃ : matrixValue V ≤ matrixValue (fun a c => (F a c : ℝ) / L) +
          (r * η + (r + 1) / L) := matrixValue_le_add fun a c => by linarith [(ih a c).2]
      push_cast
      have h₄ : ((r : ℝ) + 1 + 1) / L = (r + 1) / L + 1 / L := by ring
      rw [add_div] at h₂
      rw [h₄]
      linarith
  | _, lottery _ _ _, hD, _, _, _ => hD.elim

theorem gridValue_le {B L : ℕ} {η : ℝ} (hη : 0 < η) (hL : 0 < L) {r : ℕ} (D : PublicDebate r)
    (hD : D.IsBasic) (hM : D.MenusLE (2 ^ (B + 1))) {σ : D.Path → ℝ}
    (hσ : ∀ h, 0 ≤ σ h ∧ σ h ≤ 1) : D.gridValue (listLength B η) L σ ≤ L := by
  have h := (gridValue_approx hη hL D hD hM hσ).1.trans (gameValue_mem D hσ).2
  rw [div_le_one (Nat.cast_pos.mpr hL)] at h
  exact_mod_cast h

/-! ### A threshold as a formula -/

/-- The factor by which one round increases the number of gates. "Each expansion has at most
`2^{s(B+1)}` lists, at most `2^{B+1+sL}` choices of `(b,T)` per list and at most `sL` children per
choice." Here `M` bounds the menus. -/
def gridSize (M s L : ℕ) : ℕ := 4 * (M ^ s * (M * 2 ^ (s * L)) * (s * L))

theorem four_le_gridSize {M s L : ℕ} (hM : 1 ≤ M) (hs : 0 < s) (hL : 0 < L) :
    4 ≤ gridSize M s L := by
  have h₁ : 0 < M ^ s * (M * 2 ^ (s * L)) * (s * L) := by positivity
  unfold gridSize
  omega

/-- (3.3) "The final OR in one round merges with the initial OR in the next." The thresholds of the
rounded value of a game with `r + 1` rounds have formulae of depth `2r + 3` with an OR at the root.
The terminal tests may be decision trees of depth `Q`, as in Corollary 3.8. "Each bottom OR
combines at most `sL` terminal tests and has a decision tree of depth at most `QsL`. Exclude each
rejecting path by one clause and merge the AND of this CNF into the parent AND." -/
theorem hasFormula_gridValue {n M s L Q : ℕ} (hM₁ : 1 ≤ M) (hs : 0 < s) (hL : 0 < L) : (r : ℕ) →
    (D : PublicDebate (r + 1)) → D.IsBasic → D.MenusLE M → (σ : Word n → D.Path → ℝ) →
      (∀ h ℓ, HasTree Q fun z => ℓ ≤ ⌊L * σ z h⌋₊) → (∀ z h, 0 ≤ σ z h ∧ σ z h ≤ 1) →
        (∀ r' (D' : PublicDebate r') (σ' : D'.Path → ℝ), D'.IsBasic → D'.MenusLE M →
          (∀ h, 0 ≤ σ' h ∧ σ' h ≤ 1) → D'.gridValue s L σ' ≤ L) →
        ∀ k, 1 ≤ k → k ≤ L → HasFormula (Q * (s * L)) (2 * r + 3) true (gridSize M s L ^ (r + 1))
          fun z => k ≤ D.gridValue s L (σ z)
  | r, stop, _, _, σ, htree, _, _, k, _, _ => by
    refine ((htree () k).hasFormula (2 * r + 1) true).mono ?_ ?_
    · exact Nat.le_mul_of_pos_right Q (by positivity)
    · have h₁ : 2 * r + 1 + 1 ≤ 4 ^ (r + 1) := by
        have := Nat.lt_pow_self (n := r + 1) (show 1 < 4 by norm_num)
        have h₂ : 4 ^ (r + 1) = 2 ^ (r + 1) * 2 ^ (r + 1) := (mul_pow 2 2 (r + 1)).symm ▸ rfl
        have h₃ := Nat.lt_pow_self (n := r + 1) one_lt_two
        nlinarith
      exact h₁.trans (Nat.pow_le_pow_left (four_le_gridSize hM₁ hs hL) _)
  | r, round A C next, hD, hM, σ, htree, hσ, hle, k, hk, hkL => by
    classical
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    let 𝒯 := {T : Finset (Fin s × Fin L) // T.card = s * L - k * s + 1}
    let test (p : Fin s × Fin L) (a : Fin s → A) (c : C) (z : Word n) : Prop :=
      p.2.val + 1 ≤ (next (a p.1) c).gridValue s L fun h => σ z ⟨a p.1, c, h⟩
    have hcardA : Fintype.card (Fin s → A) ≤ M ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact Nat.pow_le_pow_left hM.1 s
    have hcardT : Fintype.card (C × 𝒯) ≤ M * 2 ^ (s * L) := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card]
      refine Nat.mul_le_mul hM.2.1 ((Fintype.card_subtype_le _).trans_eq ?_)
      simp
    have hT (T : 𝒯) : T.val.card ≤ s * L := by
      have := T.val.card_le_univ
      simpa using this
    have hiff (z : Word n) : k ≤ (round A C next).gridValue s L (σ z) ↔
        Gate true fun a : Fin s → A => Gate false fun cT : C × 𝒯 =>
          ∃ p ∈ cT.2.val, test p a cT.1 z := by
      refine (le_gridValue_round hs next (σ z) k).trans (exists_congr fun a => ?_)
      rw [gate_false, Prod.forall]
      refine forall_congr' fun c => ?_
      refine (mul_le_sum_iff hkL fun j => hle _ _ _ (hD _ _) (hM.2.2 _ _) fun h => hσ _ _).trans ?_
      exact ⟨fun h T => h T.val T.property, fun h T hT => h ⟨T, hT⟩⟩
    have hpos : 1 ≤ M ^ s * (M * 2 ^ (s * L)) * (s * L) := by
      have : 0 < M ^ s * (M * 2 ^ (s * L)) * (s * L) := by positivity
      omega
    have hsL : 1 ≤ s * L := by
      have : 0 < s * L := by positivity
      omega
    cases r with
    | zero =>
      have htest (a : Fin s → A) (cT : C × 𝒯) :
          HasFormula (Q * (s * L)) 2 false 1 fun z => ∃ p ∈ cT.2.val, test p a cT.1 z := by
        refine ((HasTree.exists_mem (u := Q) cT.2.val fun p _ => ?_).mono ?_).hasFormula_two false
        · have key (D : PublicDebate 0) (hD : D.IsBasic) (σ : Word n → D.Path → ℝ)
              (h : ∀ h ℓ, HasTree Q fun z => ℓ ≤ ⌊L * σ z h⌋₊) (ℓ : ℕ) :
              HasTree Q fun z => ℓ ≤ D.gridValue s L (σ z) := by
            cases D with
            | stop => exact h () ℓ
            | lottery => exact hD.elim
          exact key (next (a p.1) cT.1) (hD _ _) (fun z h => σ z ⟨a p.1, cT.1, h⟩)
            (fun h ℓ => htree _ ℓ) _
        · rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left Q (hT cT.2)
      refine ((HasFormula.gate (c := true) fun a =>
        HasFormula.merge (c := false) (htest a)).congr hiff).mono le_rfl ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.zero_add, pow_one, gridSize]
      have h₁ := Nat.mul_le_mul hcardA (Nat.add_le_add_left
        (Nat.mul_le_mul_right 1 hcardT) 1)
      have h₂ : 1 ≤ M ^ s := Nat.one_le_pow _ _ hM₁
      have h₃ : 1 ≤ M * 2 ^ (s * L) := Nat.mul_pos hM₁ (by positivity)
      have h₄ : M ^ s ≤ M ^ s * (M * 2 ^ (s * L)) := Nat.le_mul_of_pos_right _ h₃
      have h₅ : M ^ s * (M * 2 ^ (s * L)) ≤ M ^ s * (M * 2 ^ (s * L)) * (s * L) :=
        Nat.le_mul_of_pos_right _ hsL
      have h₆ : M ^ s * (1 + M * 2 ^ (s * L) * 1) = M ^ s + M ^ s * (M * 2 ^ (s * L)) := by ring
      rw [h₆] at h₁
      omega
    | succ r =>
      have htest (a : Fin s → A) (cT : C × 𝒯) :
          HasFormula (Q * (s * L)) (2 * r + 3) true (1 + s * L * gridSize M s L ^ (r + 1))
            fun z => ∃ p ∈ cT.2.val, test p a cT.1 z := by
        refine ((HasFormula.merge (ι := cT.2.val) (c := true) fun p =>
          hasFormula_gridValue hM₁ hs hL r (next (a p.val.1) cT.1) (hD _ _) (hM.2.2 _ _)
            (fun z h => σ z ⟨a p.val.1, cT.1, h⟩) (fun h ℓ => htree _ ℓ) (fun z h => hσ _ _) hle
            (p.val.2.val + 1) (by omega) p.val.2.isLt).congr fun z => ?_).mono le_rfl ?_
        · rw [gate_true]
          exact ⟨fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩, fun ⟨⟨p, hp⟩, h⟩ => ⟨p, hp, h⟩⟩
        · rw [Fintype.card_coe]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hT cT.2)) 1
      refine ((HasFormula.gate (d := 2 * r + 3) (c := true) fun a =>
        HasFormula.gate (d := 2 * r + 2) (c := false) (htest a)).congr hiff).mono le_rfl ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, smul_eq_mul,
        smul_eq_mul, pow_succ _ (r + 1)]
      set X := gridSize M s L ^ (r + 1)
      have hX : 1 ≤ X := Nat.one_le_pow _ _
        (le_trans (by norm_num) (four_le_gridSize hM₁ hs hL))
      refine (Nat.add_le_add_left (Nat.mul_le_mul hcardA (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hcardT) 1)) 1).trans ?_
      rw [gridSize]
      have h₁ : 1 ≤ M ^ s := Nat.one_le_pow _ _ hM₁
      have h₂ : 1 ≤ M * 2 ^ (s * L) := Nat.mul_pos hM₁ (by positivity)
      have h₃ : 1 ≤ s * L * X := Nat.mul_pos hsL hX
      generalize M ^ s = a at *
      generalize M * 2 ^ (s * L) = b at *
      have h₄ : 1 ≤ b * (s * L * X) := Nat.mul_pos h₂ h₃
      have h₅ : b ≤ b * (s * L * X) := Nat.le_mul_of_pos_right _ h₃
      have h₆ : a ≤ a * (b * (s * L * X)) := Nat.le_mul_of_pos_right _ h₄
      have h₇ : a * b ≤ a * (b * (s * L * X)) := Nat.mul_le_mul_left a h₅
      have h₈ : X * (4 * (a * b * (s * L))) = 4 * (a * (b * (s * L * X))) := by ring
      have h₉ : a * (1 + b * (1 + s * L * X)) = a + a * b + a * (b * (s * L * X)) := by ring
      rw [h₈, h₉]
      omega
  | _, lottery _ _ _, hD, _, _, _, _, _, _, _, _ => hD.elim

/-! ### The size of the formulae -/

theorem logb_gridSize_le {b s L : ℕ} (hs : 0 < s) (hL : 0 < L) :
    logb 2 (gridSize (2 ^ b) s L) ≤ 2 + s * b + b + 2 * (s * L) := by
  have h : gridSize (2 ^ b) s L ≤ 2 ^ (2 + s * b + b + 2 * (s * L)) := by
    have h₁ : s * L ≤ 2 ^ (s * L) := (Nat.lt_pow_self one_lt_two).le
    calc gridSize (2 ^ b) s L ≤ 4 * ((2 ^ b) ^ s * (2 ^ b * 2 ^ (s * L)) * 2 ^ (s * L)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ h₁)
      _ = 2 ^ (2 + s * b + b + 2 * (s * L)) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add,
            ← pow_add]
          congr 1
          ring
  have hpos : 0 < gridSize (2 ^ b) s L :=
    lt_of_lt_of_le (by norm_num) (four_le_gridSize Nat.one_le_two_pow hs hL)
  rw [logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos)]
  have h' : (gridSize (2 ^ b) s L : ℝ) ≤ (2 : ℝ) ^ (2 + s * b + b + 2 * (s * L)) := by
    exact_mod_cast h
  refine h'.trans_eq ?_
  rw [← rpow_natCast]
  push_cast
  rfl

/-- The list length is at most a constant times the cost, for a fixed error `η`. -/
theorem listLength_le {b : ℕ} (hb : 1 ≤ b) {η : ℝ} (hη : 0 < η) :
    (listLength (b - 1) η : ℝ) ≤ b * (1 / η ^ 2 + 1) := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlog₁ : log 2 < 1 := by linarith [log_two_lt_d9]
  have hb' : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have h₂ : (((b - 1 : ℕ) : ℝ) + 1) = b := by
    rw [Nat.cast_sub hb]
    push_cast
    ring
  have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ ((b : ℝ) * log 2 + 1) / (2 * η ^ 2) by
    positivity)).le
  rw [listLength, h₂]
  refine h₁.trans ?_
  have h₃ : (b * log 2 + 1) / (2 * η ^ 2) ≤ 2 * b / (2 * η ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h₄ : 2 * (b : ℝ) / (2 * η ^ 2) = b * (1 / η ^ 2) := by field_simp
  rw [h₄] at h₃
  linarith

end PublicDebate

open PublicDebate

/-- The grid approximation of Lemma 3.3 with explicit parameters. If every menu has at most
`2^(B+1)` members, take `η = κ/(2r)`, `L = ⌈2(r+1)/κ⌉` and the list length `s` of Lemma 3.2. The
value is within `κ` of a function on the grid `{0, 1/L, …, 1}`, and each of its thresholds has an
alternating formula with an OR at the root, depth `2r+1`, bottom width at most `QsL`, and at most
`(gridSize)^r` gates above the bottom. The terminal scores may depend on `Q` adaptive reads. -/
theorem exists_grid {r n B Q : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) {T : Type}
    (G : BasicGame (ReadTree n T Q) r) (hM : G.debate.MenusLE (2 ^ (B + 1))) {φ : T → ℝ}
    (hφ : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) {s L : ℕ} (hs : s = listLength B (κ / (2 * r)))
    (hL : L = ⌈2 * (r + 1) / κ⌉₊) :
    ∃ U : Word n → ℕ, (∀ z, U z ≤ L ∧ (U z : ℝ) / L ≤ G.value (fun z t => φ (t.eval z)) z ∧
        G.value (fun z t => φ (t.eval z)) z ≤ U z / L + κ) ∧
      ∀ k, 1 ≤ k → k ≤ L →
        HasFormula (Q * (s * L)) (2 * r + 1) true (gridSize (2 ^ (B + 1)) s L ^ r) fun z =>
          k ≤ U z := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hr' : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  have hη : 0 < κ / (2 * (q + 1 : ℕ)) := by positivity
  have hLreal : 2 * ((q + 1 : ℕ) + 1) / κ ≤ (L : ℝ) := hL ▸ Nat.le_ceil _
  have hL₀ : 0 < L := hL ▸ Nat.ceil_pos.mpr (by positivity)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  let σ (z : Word n) (h : G.debate.Path) : ℝ := φ ((G.judge h).eval z)
  refine ⟨fun z => G.debate.gridValue s L (σ z), fun z => ?_, fun k hk hkL => ?_⟩
  · have happ := gridValue_approx hη hL₀ G.debate G.isBasic hM (σ := σ z) fun h => hφ _
    rw [← hs] at happ
    refine ⟨hs ▸ gridValue_le hη hL₀ G.debate G.isBasic hM fun h => hφ _, happ.1,
      happ.2.trans ?_⟩
    have h₁ : ((q + 1 : ℕ) : ℝ) * (κ / (2 * (q + 1 : ℕ))) = κ / 2 := by field_simp
    have h₂ : (((q + 1 : ℕ) : ℝ) + 1) / L ≤ κ / 2 := by
      rw [div_le_iff₀ hκ] at hLreal
      rw [div_le_div_iff₀ hL' two_pos]
      linarith
    linarith
  · exact hasFormula_gridValue Nat.one_le_two_pow (hs ▸ listLength_pos B hη) hL₀ q G.debate
      G.isBasic hM σ (fun h ℓ => HasTree.of_read (G.judge h) fun t => ℓ ≤ ⌊L * φ t⌋₊)
      (fun z h => hφ _) (fun r' D' σ' hD' hM' hσ' => hs ▸ gridValue_le hη hL₀ D' hD' hM' hσ')
      k hk hkL

/-- **Lemma 3.3** (the value on a grid). Fix `r ≥ 1` and `0 < κ < 1`. Consider a public game of
cost `B` in at most `r` rounds without chance moves, whose terminal score is a number in `[0,1]`
determined by the transcript and one source bit. There is a positive integer `L = O_{r,κ}(1)` and an
approximation `V̂` with values on the grid `{0, 1/L, …, 1}` such that `‖V̂ − V‖_∞ ≤ κ`. Every test
`[V̂ ≥ k/L]`, `1 ≤ k ≤ L`, has an alternating formula with an OR at the root, depth `2r + 1`, bottom
fan-in at most `w` and at most `S` gates above the bottom, where `w = O_{r,κ}(B+1)` and
`log(2+S) = O_{r,κ}((B+1)²)`. Here `V̂ = U/L` for an integer-valued function `U`. -/
theorem value_on_a_grid {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∀ (n : ℕ) (G : BasicGame (ReadTree n ℝ 1) r)
      (E : G.debate.PaidBits), (∀ h z, 0 ≤ (G.judge h).eval z ∧ (G.judge h).eval z ≤ 1) →
        ∃ (U : Word n → ℕ) (w S : ℕ), (∀ z, U z ≤ L) ∧
          (∀ z, |(U z : ℝ) / L - G.value (fun z t => t.eval z) z| ≤ κ) ∧
          (w : ℝ) ≤ c * (E.cost + 1) ∧ logb 2 (2 + S) ≤ c * ((E.cost : ℝ) + 1) ^ 2 ∧
          ∀ k, 1 ≤ k → k ≤ L → HasFormula w (2 * r + 1) true S fun z => k ≤ U z := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hη : 0 < κ / (2 * r) := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈2 * ((r : ℝ) + 1) / κ⌉₊ := ⟨_, rfl⟩
  have hL₀ : 0 < L := hL ▸ Nat.ceil_pos.mpr (by positivity)
  set a : ℝ := 1 / (κ / (2 * r)) ^ 2 + 1 with ha
  have ha₀ : 0 < a := by positivity
  refine ⟨L, a * L + (1 + r * (2 + a + 1 + 2 * (a * L))), hL₀, by positivity,
    fun n G E hscore => ?_⟩
  -- Clamp the scores. This changes nothing, since they lie in `[0,1]`.
  obtain ⟨U, hU, hform⟩ := exists_grid (B := E.cost) hr hκ G E.menusLE
    (φ := fun t => max 0 (min t 1)) (fun t => ⟨le_max_left _ _, max_le zero_le_one
      (min_le_right _ _)⟩) rfl hL
  have hclamp : (fun (z : Word n) (h : G.debate.Path) => max 0 (min ((G.judge h).eval z) 1)) =
      fun z h => (G.judge h).eval z := funext fun z => funext fun h => by
    rw [min_eq_left (hscore h z).2, max_eq_right (hscore h z).1]
  have hvalue (z : Word n) : G.value (fun z t => max 0 (min (t.eval z) 1)) z =
      G.value (fun z t => t.eval z) z :=
    congrArg G.debate.gameValue (congrFun hclamp z)
  simp only [hvalue] at hU
  set s := listLength E.cost (κ / (2 * r)) with hs
  have hs₀ : 0 < s := listLength_pos _ hη
  have hB : (0 : ℝ) ≤ E.cost := Nat.cast_nonneg _
  have hsle : (s : ℝ) ≤ a * (E.cost + 1) := by
    have := listLength_le (b := E.cost + 1) (by omega) hη
    rw [Nat.add_sub_cancel] at this
    push_cast at this
    linarith
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  refine ⟨U, 1 * (s * L), gridSize (2 ^ (E.cost + 1)) s L ^ r, fun z => (hU z).1, fun z => ?_, ?_,
    ?_, hform⟩
  · rw [abs_le]
    constructor <;> linarith [(hU z).2.1, (hU z).2.2]
  · push_cast
    have h₁ : (s : ℝ) * L ≤ a * (E.cost + 1) * L := mul_le_mul_of_nonneg_right hsle hL'.le
    have h₂ : 0 ≤ (1 + r * (2 + a + 1 + 2 * (a * L))) * ((E.cost : ℝ) + 1) := by positivity
    linarith
  · have hgrid := logb_gridSize_le (b := E.cost + 1) hs₀ hL₀
    have hfour := four_le_gridSize (Nat.one_le_two_pow (n := E.cost + 1)) hs₀ hL₀
    set g := gridSize (2 ^ (E.cost + 1)) s L
    have hg : (4 : ℝ) ≤ g := by exact_mod_cast hfour
    have hgr : (4 : ℝ) ≤ (g : ℝ) ^ r := hg.trans (le_self_pow₀ (by linarith) (by omega))
    have h₁ : logb 2 (2 + (g ^ r : ℕ)) ≤ 1 + r * logb 2 g := by
      have : 2 + ((g ^ r : ℕ) : ℝ) ≤ 2 * (g : ℝ) ^ r := by push_cast; linarith
      refine (logb_le_logb_of_le one_lt_two (by positivity) this).trans_eq ?_
      rw [logb_mul two_ne_zero (by positivity), logb_self_eq_one one_lt_two, logb_pow]
    refine h₁.trans ?_
    push_cast at hgrid
    have hX : (1 : ℝ) ≤ E.cost + 1 := by linarith
    generalize (E.cost : ℝ) + 1 = X at *
    have hX₂ : X ≤ X ^ 2 := by nlinarith
    have hX₁ : 1 ≤ X ^ 2 := by nlinarith
    have hg₁ : logb 2 g ≤ (2 + a + 1 + 2 * (a * L)) * X ^ 2 := by
      refine hgrid.trans ?_
      have h₂ : s * X ≤ a * X ^ 2 := by nlinarith
      have h₃ : s * L ≤ a * L * X ^ 2 := by
        have : s * L ≤ a * X * L := mul_le_mul_of_nonneg_right hsle hL'.le
        have : a * L * X ≤ a * L * X ^ 2 := mul_le_mul_of_nonneg_left hX₂ (by positivity)
        linarith
      nlinarith
    have h₄ := mul_le_mul_of_nonneg_left hg₁ hr'.le
    have h₅ : 0 ≤ a * L * X ^ 2 := by positivity
    nlinarith

end TrulyConcurrentDebate
