module

public import TrulyConcurrentDebate.RossmanTail

/-!
# Live variables and the second moment of the decision-tree depth

Rossman's proof of Theorem 4 bounds the decision-tree depth `D(Φ↾R_p)` by the number of variables
of `Φ`: "We further assume that `Φ` has bottom fan-in `≤ s`; otherwise it is easily shown that
`as(Φ) = O(as(Φ′))` where `Φ′` is obtained from `Φ` by replacing every bottom AND (resp. OR) gate
with fan-in `> s` with 0 (resp. 1). In particular, `Φ` has leafsize `≤ s^2`, so it depends on
`≤ s^2` distinct variables."

The formalization does not make this reduction. In its place this file bounds the second moment of
the depth: `E[D(Φ↾ρ)^2] ≤ 32 |Φ|^3` for `ρ ∼ R_p` with `p ≤ 1/2` (`sum_W_treeDepth_sq`). The proof
of Theorem 4 then uses `D ≤ K + D^2/K` where Rossman uses `D ≤ s^2`.

The bound comes from the live variables. A gate is fixed by `ρ` (`Killed`) if one of its inputs is
fixed to the value that decides the gate. The live variables of a formula (`live`) are the free
variables of its literals, except below a fixed gate. `Φ↾ρ` depends only on its live variables, and
their number is at most the sum, over the gates `G` that are not fixed, of the number `Y_G` of free
variables among the literal inputs of `G`. A gate whose literal inputs have `m` variables is not
fixed with probability at most `((1+p)/2)^m ≤ (3/4)^m`, so `E[Y_G^2] ≤ m^2 (3/4)^m ≤ 32`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Rossman

open Switching

variable {n : ℕ}

/-! ### Fixed gates and live variables -/

/-- The variable of an input that is a literal. -/
def leafSupport : WideFormula n → Finset (Fin n)
  | .leaf s => s.support
  | _ => ∅

/-- The variables of the inputs of a gate that are literals. -/
def leafVars {ι : Type} [Fintype ι] (φ : ι → WideFormula n) : Finset (Fin n) :=
  Finset.univ.biUnion fun j => leafSupport (φ j)

/-- `θ` fixes the gate with inputs `φ`: some input takes, under `θ`, the value that decides the
gate (true for an OR, false for an AND), whatever the free variables are. -/
def Killed (c : Bool) {ι : Type} (φ : ι → WideFormula n) (θ : Partial n) : Prop :=
  ∃ j, ∀ x, (φ j).Eval (fill θ x) ↔ c = true

theorem gate_iff_of_killed {c : Bool} {ι : Type} {φ : ι → WideFormula n} {θ : Partial n}
    (h : Killed c φ θ) (x : Word n) : (Gate c fun j => (φ j).Eval (fill θ x)) ↔ c = true := by
  obtain ⟨j, hj⟩ := h
  have := hj x
  cases c with
  | false =>
    simp only [gate_false, Bool.false_eq_true, iff_false, not_forall] at this ⊢
    exact ⟨j, this⟩
  | true =>
    simp only [gate_true, iff_true] at this ⊢
    exact ⟨j, this⟩

/-- A variable of a literal input fixes the gate when it takes one of its values. -/
theorem exists_killing {c : Bool} {ι : Type} [Fintype ι] {φ : ι → WideFormula n} {v : Fin n}
    (hv : v ∈ leafVars φ) : ∃ b, ∀ θ : Partial n, θ v = some b → Killed c φ θ := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
  cases hφ : φ j with
  | leaf s =>
    rw [hφ] at hj
    cases s with
    | const b => simp [leafSupport, Source.support] at hj
    | bit i c' =>
      simp only [leafSupport, Source.support, Finset.mem_singleton] at hj
      subst hj
      refine ⟨xor c c', fun θ hθ => ⟨j, fun x => ?_⟩⟩
      rw [hφ]
      change (Source.bit v c').eval (fill θ x) = true ↔ c = true
      simp only [Source.eval, fill, hθ, Option.getD_some, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false]
  | gate c' ι' φ' =>
    rw [hφ] at hj
    simp [leafSupport] at hj

open Classical in
/-- The live variables of a formula under `θ`: the free variables of its literals, except below a
gate that `θ` fixes. -/
noncomputable def live (θ : Partial n) : WideFormula n → Finset (Fin n)
  | .leaf s => s.support.filter fun i => θ i = none
  | @WideFormula.gate _ c ι _ φ =>
    if Killed c φ θ then ∅ else (Finset.univ : Finset ι).biUnion fun j => live θ (φ j)

theorem live_leaf (θ : Partial n) (s : Source n) :
    live θ (.leaf s) = s.support.filter fun i => θ i = none := rfl

theorem live_gate (θ : Partial n) (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n) :
    live θ (.gate c ι φ) = haveI := Classical.propDecidable (Killed c φ θ)
      if Killed c φ θ then ∅ else Finset.univ.biUnion fun j => live θ (φ j) := rfl

/-- `Φ↾θ` depends only on the live variables. -/
theorem eval_congr_live (θ : Partial n) (Ψ : WideFormula n) {x y : Word n}
    (h : ∀ i ∈ live θ Ψ, x i = y i) : Ψ.Eval (fill θ x) ↔ Ψ.Eval (fill θ y) := by
  induction Ψ with
  | leaf s =>
    change s.eval (fill θ x) = true ↔ s.eval (fill θ y) = true
    rw [Source.eval_congr s fun i hi => ?_]
    unfold fill
    rcases hθ : θ i with _ | b
    · simp only [Option.getD_none]
      exact h i (by rw [live_leaf]; exact Finset.mem_filter.mpr ⟨hi, hθ⟩)
    · rfl
  | gate c ι φ ih =>
    by_cases hk : Killed c φ θ
    · exact (gate_iff_of_killed hk x).trans (gate_iff_of_killed hk y).symm
    · have hlive : live θ (.gate c ι φ) = Finset.univ.biUnion fun j => live θ (φ j) := by
        rw [live_gate]
        simp [hk]
      exact gate_congr fun j => ih j fun i hi =>
        h i (by rw [hlive]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)

theorem treeDepth_le_card_live (θ : Partial n) (Ψ : WideFormula n) :
    treeDepth (fun x => Ψ.Eval (fill θ x)) ≤ (live θ Ψ).card :=
  treeDepth_le (hasTree_of_depends _ fun _ _ h => eval_congr_live θ Ψ h)

/-! ### Counting the live variables -/

open Classical in
/-- `Y_G`: the number of free variables among the literal inputs of a gate that `θ` does not fix. -/
noncomputable def Ycount (θ : Partial n) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) : ℕ :=
  if Killed c φ θ then 0 else ((leafVars φ).filter fun v => θ v = none).card

/-- `Σ_G Y_G` over the gates `G` of a formula. -/
noncomputable def Zsum (θ : Partial n) : WideFormula n → ℕ
  | .leaf _ => 0
  | @WideFormula.gate _ c ι _ φ => Ycount θ c φ + ∑ j : ι, Zsum θ (φ j)

/-- `max_G Y_G` over the gates `G` of a formula. -/
noncomputable def Ymax (θ : Partial n) : WideFormula n → ℕ
  | .leaf _ => 0
  | @WideFormula.gate _ c ι _ φ =>
    max (Ycount θ c φ) ((Finset.univ : Finset ι).sup fun j => Ymax θ (φ j))

/-- `Σ_G Y_G^2` over the gates `G` of a formula. -/
noncomputable def Zsq (θ : Partial n) : WideFormula n → ℕ
  | .leaf _ => 0
  | @WideFormula.gate _ c ι _ φ => Ycount θ c φ ^ 2 + ∑ j : ι, Zsq θ (φ j)

/-- The live variables of a formula whose top is a gate; none for a literal. -/
noncomputable def gateLive (θ : Partial n) : WideFormula n → Finset (Fin n)
  | .leaf _ => ∅
  | @WideFormula.gate _ c ι _ φ => live θ (.gate c ι φ)

section Equations

variable (θ : Partial n) (c : Bool) {ι : Type} [Fintype ι] (φ : ι → WideFormula n)

theorem zsum_gate : Zsum θ (.gate c ι φ) = Ycount θ c φ + ∑ j, Zsum θ (φ j) := rfl

theorem ymax_gate :
    Ymax θ (.gate c ι φ) = max (Ycount θ c φ) (Finset.univ.sup fun j => Ymax θ (φ j)) := rfl

theorem zsq_gate : Zsq θ (.gate c ι φ) = Ycount θ c φ ^ 2 + ∑ j, Zsq θ (φ j) := rfl

theorem gateLive_gate : gateLive θ (.gate c ι φ) = live θ (.gate c ι φ) := rfl

end Equations

theorem live_subset (θ : Partial n) (Ψ : WideFormula n) :
    live θ Ψ ⊆ ((leafSupport Ψ).filter fun i => θ i = none) ∪ gateLive θ Ψ := by
  classical
  cases Ψ with
  | leaf s => exact Finset.subset_union_left
  | gate c ι φ => exact Finset.subset_union_right

/-- The live variables of a gate number at most `Σ_G Y_G`. -/
theorem card_gateLive_le (θ : Partial n) (Ψ : WideFormula n) :
    (gateLive θ Ψ).card ≤ Zsum θ Ψ := by
  classical
  induction Ψ with
  | leaf s => exact le_of_eq rfl
  | gate c ι φ ih =>
    rw [gateLive_gate, zsum_gate, live_gate]
    by_cases hk : Killed c φ θ
    · simp [hk]
    · simp only [hk, ite_false]
      have hY : Ycount θ c φ = ((leafVars φ).filter fun v => θ v = none).card := by
        simp [Ycount, hk]
      have hsub : (Finset.univ.biUnion fun j => live θ (φ j)) ⊆
          ((leafVars φ).filter fun v => θ v = none) ∪
            Finset.univ.biUnion fun j => gateLive θ (φ j) := by
        intro i hi
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hi
        rcases Finset.mem_union.mp (live_subset θ (φ j) hj) with h | h
        · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h₁⟩, h₂⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ Ycount θ c φ + ∑ j, (gateLive θ (φ j)).card := by
            rw [hY]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ih j) _

theorem zsum_le (θ : Partial n) (Ψ : WideFormula n) : Zsum θ Ψ ≤ Ψ.size * Ymax θ Ψ := by
  induction Ψ with
  | leaf s => exact le_of_eq rfl
  | gate c ι φ ih =>
    rw [zsum_gate, ymax_gate, size_gate]
    set M := max (Ycount θ c φ) (Finset.univ.sup fun j => Ymax θ (φ j))
    have h₁ : Ycount θ c φ ≤ M := le_max_left _ _
    have h₂ (j : ι) : Ymax θ (φ j) ≤ M :=
      (Finset.le_sup (f := fun j => Ymax θ (φ j)) (Finset.mem_univ j)).trans (le_max_right _ _)
    calc Ycount θ c φ + ∑ j, Zsum θ (φ j) ≤ M + ∑ j, (φ j).size * M :=
          Nat.add_le_add h₁ (Finset.sum_le_sum fun j _ =>
            (ih j).trans (Nat.mul_le_mul_left _ (h₂ j)))
      _ = (1 + ∑ j, (φ j).size) * M := by
          rw [← Finset.sum_mul]
          ring

theorem ymax_sq_le (θ : Partial n) (Ψ : WideFormula n) : Ymax θ Ψ ^ 2 ≤ Zsq θ Ψ := by
  induction Ψ with
  | leaf s => exact le_of_eq rfl
  | gate c ι φ ih =>
    rw [ymax_gate, zsq_gate]
    have key : (Finset.univ.sup fun j => Ymax θ (φ j)) ^ 2 ≤ ∑ j, Zsq θ (φ j) := by
      rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he | hne
      · simp [he]
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne fun j => Ymax θ (φ j)
        rw [hj]
        exact (ih j).trans (Finset.single_le_sum (f := fun j => Zsq θ (φ j))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
    rcases max_choice (Ycount θ c φ) (Finset.univ.sup fun j => Ymax θ (φ j)) with h | h <;>
      rw [h]
    · exact Nat.le_add_right _ _
    · exact key.trans (Nat.le_add_left _ _)

/-- `D(Φ↾θ)^2 ≤ |Φ|^2 Σ_G Y_G^2` for a formula whose top is a gate. -/
theorem treeDepth_sq_le (θ : Partial n) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) :
    treeDepth (fun x => (WideFormula.gate c ι φ).Eval (fill θ x)) ^ 2 ≤
      (WideFormula.gate c ι φ).size ^ 2 * Zsq θ (.gate c ι φ) := by
  have h₁ := treeDepth_le_card_live θ (.gate c ι φ)
  have h₂ := card_gateLive_le θ (.gate c ι φ)
  rw [gateLive_gate] at h₂
  have h₃ := zsum_le θ (.gate c ι φ)
  calc _ ≤ ((WideFormula.gate c ι φ).size * Ymax θ (.gate c ι φ)) ^ 2 :=
        Nat.pow_le_pow_left (h₁.trans (h₂.trans h₃)) 2
    _ = (WideFormula.gate c ι φ).size ^ 2 * Ymax θ (.gate c ι φ) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (ymax_sq_le θ _)

/-! ### The second moment -/

/-- The probability of a box under `R_p`: the coordinates of `θ` are independent. -/
theorem sum_W_box (p : ℝ) (S : Fin n → Option Bool → Prop) [∀ i, DecidablePred (S i)] :
    ∑ θ : Partial n, W p θ * (if ∀ i, S i (θ i) then 1 else 0) =
      ∏ i, ∑ o, if S i o then wt p o else 0 := by
  classical
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  by_cases h : ∀ i, S i (θ i)
  · simp [h, W]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    simp only [h, ite_false, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- `m^2 (3/4)^m ≤ 32`. -/
theorem sq_mul_pow_le (m : ℕ) : (m : ℝ) ^ 2 * (3 / 4) ^ m ≤ 32 := by
  have hlog : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at this ⊢
    linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx : (m : ℝ) / 4 ≤ m * Real.log (4 / 3) := by nlinarith
  have hx₀ : 0 ≤ (m : ℝ) * Real.log (4 / 3) := le_trans (by positivity) hx
  have h43 : Real.exp (m * Real.log (4 / 3)) = (4 / 3) ^ m := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hexp : ((m : ℝ) * Real.log (4 / 3)) ^ 2 / 2 ≤ (4 / 3) ^ m := by
    rw [← h43]
    nlinarith [Real.quadratic_le_exp_of_nonneg hx₀]
  have hsq : (m : ℝ) ^ 2 ≤ 32 * (4 / 3) ^ m := by
    have : ((m : ℝ) / 4) ^ 2 ≤ ((m : ℝ) * Real.log (4 / 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    nlinarith
  calc (m : ℝ) ^ 2 * (3 / 4) ^ m ≤ 32 * (4 / 3) ^ m * (3 / 4) ^ m :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 32 := by
        rw [mul_assoc, ← mul_pow]
        norm_num

/-- `E[Y_G^2] ≤ 32` for `p ≤ 1/2`. -/
theorem sum_W_Ycount_sq {p : ℝ} (h₀ : 0 ≤ p) (hp : p ≤ 1 / 2) (c : Bool) {ι : Type} [Fintype ι]
    (φ : ι → WideFormula n) : ∑ θ : Partial n, W p θ * (Ycount θ c φ : ℝ) ^ 2 ≤ 32 := by
  classical
  have hk : ∀ v ∈ leafVars φ, ∃ b, ∀ θ : Partial n, θ v = some b → Killed c φ θ :=
    fun v hv => exists_killing hv
  choose! kv hkv using hk
  let S : Fin n → Option Bool → Prop := fun i o => i ∈ leafVars φ → o ≠ some (kv i)
  set m := (leafVars φ).card with hm
  have hle (θ : Partial n) :
      (Ycount θ c φ : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (if ∀ i, S i (θ i) then 1 else 0) := by
    unfold Ycount
    split_ifs with h₁ h₂ h₂
    · simp
    · simp
    · rw [mul_one]
      gcongr
      exact Finset.card_filter_le _ _
    · exfalso
      simp only [S, not_forall, not_not] at h₂
      obtain ⟨i, hi, hθ⟩ := h₂
      exact h₁ (hkv i hi θ hθ)
  have hfac (i : Fin n) :
      (∑ o, if S i o then wt p o else 0) = if i ∈ leafVars φ then (1 + p) / 2 else 1 := by
    by_cases hi : i ∈ leafVars φ
    · simp only [S, hi, true_imp_iff, Fintype.sum_option, Fintype.sum_bool]
      cases kv i <;> simp [wt] <;> ring
    · simp only [S, hi, false_imp_iff, ite_true, ite_false]
      exact sum_wt p
  calc ∑ θ : Partial n, W p θ * (Ycount θ c φ : ℝ) ^ 2
      ≤ ∑ θ : Partial n, W p θ * ((m : ℝ) ^ 2 * (if ∀ i, S i (θ i) then 1 else 0)) :=
        Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left (hle θ) (W_nonneg h₀ (by linarith) θ)
    _ = (m : ℝ) ^ 2 * ∏ i, ∑ o, if S i o then wt p o else 0 := by
        rw [← sum_W_box p S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        ring
    _ = (m : ℝ) ^ 2 * ((1 + p) / 2) ^ m := by
        simp only [hfac]
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hm]
    _ ≤ (m : ℝ) ^ 2 * (3 / 4) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m)
          (by positivity)
    _ ≤ 32 := sq_mul_pow_le m

/-- `E[Σ_G Y_G^2] ≤ 32 |Φ|` for `p ≤ 1/2`. -/
theorem sum_W_zsq {p : ℝ} (h₀ : 0 ≤ p) (hp : p ≤ 1 / 2) (Ψ : WideFormula n) :
    ∑ θ : Partial n, W p θ * (Zsq θ Ψ : ℝ) ≤ 32 * Ψ.size := by
  induction Ψ with
  | leaf s => exact le_of_eq (by simp [Zsq, WideFormula.size])
  | gate c ι φ ih =>
    simp only [zsq_gate, size_gate]
    push_cast
    calc ∑ θ : Partial n, W p θ * ((Ycount θ c φ : ℝ) ^ 2 + ∑ j, (Zsq θ (φ j) : ℝ))
        = ∑ θ : Partial n, W p θ * (Ycount θ c φ : ℝ) ^ 2 +
            ∑ j, ∑ θ : Partial n, W p θ * (Zsq θ (φ j) : ℝ) := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm]
      _ ≤ 32 + ∑ j, 32 * ((φ j).size : ℝ) :=
          add_le_add (sum_W_Ycount_sq h₀ hp c φ) (Finset.sum_le_sum fun j _ => ih j)
      _ = 32 * (1 + ∑ j, ((φ j).size : ℝ)) := by
          rw [← Finset.mul_sum]
          ring

/-- **The second moment of the decision-tree depth**, in place of Rossman's bound `D ≤ s^2`:
`E_{ρ ∼ R_p}[D(Φ↾ρ)^2] ≤ 32 |Φ|^3` for `p ≤ 1/2`. -/
theorem sum_W_treeDepth_sq {p : ℝ} (h₀ : 0 ≤ p) (hp : p ≤ 1 / 2) (c : Bool) {ι : Type}
    [Fintype ι] (φ : ι → WideFormula n) :
    ∑ θ : Partial n, W p θ *
        (treeDepth (fun x => (WideFormula.gate c ι φ).Eval (fill θ x)) : ℝ) ^ 2 ≤
      32 * ((WideFormula.gate c ι φ).size : ℝ) ^ 3 := by
  set s : ℝ := ((WideFormula.gate c ι φ).size : ℝ) with hs
  calc ∑ θ : Partial n, W p θ *
        (treeDepth (fun x => (WideFormula.gate c ι φ).Eval (fill θ x)) : ℝ) ^ 2
      ≤ ∑ θ : Partial n, W p θ * (s ^ 2 * (Zsq θ (.gate c ι φ) : ℝ)) := by
        refine Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left ?_ (W_nonneg h₀ (by linarith) θ)
        rw [hs]
        exact_mod_cast treeDepth_sq_le θ c φ
    _ = s ^ 2 * ∑ θ : Partial n, W p θ * (Zsq θ (.gate c ι φ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        ring
    _ ≤ s ^ 2 * (32 * s) := by
        gcongr
        exact sum_W_zsq h₀ hp _
    _ = 32 * s ^ 3 := by ring

end Rossman

end TrulyConcurrentDebate
