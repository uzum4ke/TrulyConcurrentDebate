module

public import TrulyConcurrentDebate.Sketch

/-!
# Marking trials and selecting one

Lemma 6.3. The trials come in `M` triples, so a trial is a pair `(h, c) : Fin M × Fin 3`. Both
constructions of §6 and §7 use the same marks and selectors, so the lemma is proved here for any
events that detect a bad trial and any failures of the comparison.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The `T = 3M` trials. The triple `U_h` consists of `(h, 0), (h, 1), (h, 2)`. -/
abbrev Trial (M : ℕ) := Fin M × Fin 3

/-- The first element of a triple other than the two marked ones. -/
def firstUnmarked (c d : Fin 3) : Fin 3 :=
  if c ≠ 0 ∧ d ≠ 0 then 0 else if c ≠ 1 ∧ d ≠ 1 then 1 else 2

theorem firstUnmarked_ne (c d : Fin 3) : firstUnmarked c d ≠ c ∧ firstUnmarked c d ≠ d := by
  revert c d; decide

/-- "`J = min(U_{h_*} ∩ 𝓛)`": no unmarked element comes before the first one. -/
theorem firstUnmarked_le (c d a : Fin 3) (hc : a ≠ c) (hd : a ≠ d) : firstUnmarked c d ≤ a := by
  revert c d a; decide

theorem firstUnmarked_comm (c d : Fin 3) : firstUnmarked c d = firstUnmarked d c := by
  revert c d; decide

/-- **Equation (6.2)**, the trial `J` selected by the marks and selectors of both sides. "`h_* =
(λ₊ + λ₋) mod M`" is addition in `Fin M`. -/
def selectTrial {M : ℕ} (marks marks' : Fin M → Fin 3) (sel sel' : Fin M) : Trial M :=
  (sel + sel', firstUnmarked (marks (sel + sel')) (marks' (sel + sel')))

theorem selectTrial_comm {M : ℕ} (marks marks' : Fin M → Fin 3) (sel sel' : Fin M) :
    selectTrial marks marks' sel sel' = selectTrial marks' marks sel' sel := by
  have : sel + sel' = sel' + sel := by
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_add, Nat.add_comm]
  rw [selectTrial, selectTrial, this, firstUnmarked_comm]

/-- The draws of the honest policy: its marks, "independently and uniformly within the triples", "an
independent uniform selector", "for each audit … a fresh independent uniform tape and coordinate",
here an element of `X`, and for each comparison a fresh draw from `Y`. Draws that are not used in a
trial are made all the same. -/
abbrev Draw (M : ℕ) (X Y : Type) :=
  (Fin M → Fin 3) × Fin M × (Trial M → X) × (Trial M → Y)

section Lemma

variable {M : ℕ} {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

open scoped Classical in
/-- For fixed marks the audits in different triples use separate draws. -/
theorem expect_no_detection (detect : Trial M → X → Prop) (marks : Fin M → Fin 3) :
    expect (uniform (Trial M → X)) (fun x =>
      if ∀ h, ¬detect (h, marks h) (x (h, marks h)) then (1 : ℝ) else 0) =
        ∏ h, (1 - Pr (uniform X) {x | detect (h, marks h) x}) := by
  let g (t : Trial M) (x : X) : ℝ := if t.2 = marks t.1 ∧ detect t x then 0 else 1
  have hg (x : Trial M → X) : (if ∀ h, ¬detect (h, marks h) (x (h, marks h)) then (1 : ℝ) else 0) =
      ∏ t, g t (x t) := by
    by_cases hx : ∀ h, ¬detect (h, marks h) (x (h, marks h))
    · rw [ite_eq_left hx]
      refine (Finset.prod_eq_one fun t _ => ite_eq_right ?_).symm
      rintro ⟨ht, hd⟩
      refine hx t.1 ?_
      rwa [← ht]
    · rw [ite_eq_right hx]
      push Not at hx
      obtain ⟨h, hh⟩ := hx
      exact (Finset.prod_eq_zero (f := fun t => g t (x t)) (Finset.mem_univ (h, marks h))
        (ite_eq_left ⟨rfl, hh⟩)).symm
  simp only [hg]
  rw [uniform_pi, expect_independent_prod (fun _ : Trial M => uniform X) g, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [Finset.prod_eq_single (marks h) (fun c _ hc => ?_) (by simp)]
  · rw [Pr_eq_expect, ← expect_const_sub]
    refine congrArg (expect _) (funext fun x => ?_)
    by_cases hx : detect (h, marks h) x
    · rw [show g (h, marks h) x = 0 from ite_eq_left ⟨rfl, hx⟩, ite_eq_left (by exact hx), sub_self]
    · rw [show g (h, marks h) x = 1 from ite_eq_right fun h => hx h.2, ite_eq_right (by exact hx),
        sub_zero]
  · rw [← expect_const (uniform X) 1]
    exact congrArg (expect _) (funext fun x => ite_eq_right fun h => hc h.1)

open scoped Classical in
/-- "Independence across triples gives `Pr(no detection) ≤ ∏_h (1 − α g_h / 3) ≤ exp(−α g / 3)`",
for audits that detect trial `t` on a draw `x` when `detect t x`. -/
theorem expect_no_detection_le (detect : Trial M → X → Prop) (bad : Trial M → Prop) {α : ℝ}
    (hbad : ∀ t, bad t → α ≤ Pr (uniform X) {x | detect t x}) :
    expect (uniform (Fin M → Fin 3)) (fun marks => expect (uniform (Trial M → X)) fun x =>
      if ∀ h, ¬detect (h, marks h) (x (h, marks h)) then (1 : ℝ) else 0) ≤
        Real.exp (-(α * (Finset.univ.filter bad).card / 3)) := by
  simp only [expect_no_detection]
  let φ (h : Fin M) (c : Fin 3) : ℝ := 1 - Pr (uniform X) {x | detect (h, c) x}
  have hφ₀ (h c) : 0 ≤ φ h c := sub_nonneg.mpr (Pr_le_one _ _)
  have hφ (h c) : φ h c ≤ 1 - α * if bad (h, c) then 1 else 0 := by
    split_ifs with hb
    · rw [mul_one]
      exact sub_le_sub_left (hbad _ hb) 1
    · rw [mul_zero]
      exact sub_le_sub_left (Pr_nonneg _ _) 1
  rw [uniform_pi]
  refine (expect_independent_prod (fun _ : Fin M => uniform (Fin 3)) φ).trans_le ?_
  have hsum : α * ((Finset.univ.filter bad).card : ℝ) / 3 =
      ∑ h : Fin M, (∑ c : Fin 3, α * if bad (h, c) then (1 : ℝ) else 0) / 3 := by
    rw [← Finset.sum_div, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine congrArg (· / 3) (Finset.sum_congr rfl fun h _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by push_cast; rfl
  rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hle (h : Fin M) : expect (uniform (Fin 3)) (φ h) ≤
      Real.exp (-((∑ c : Fin 3, α * if bad (h, c) then (1 : ℝ) else 0) / 3)) := ?_
  · have h₀ (h : Fin M) : 0 ≤ expect (uniform (Fin 3)) (φ h) := expect_nonneg _ (hφ₀ h)
    gcongr with h
    · exact fun h _ => h₀ h
    · exact hle h
  refine le_trans ?_ (Real.one_sub_le_exp_neg _)
  rw [expect_uniform, Fintype.card_fin, div_le_iff₀ (by norm_num)]
  refine (Finset.sum_le_sum fun c _ => hφ h c).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- "Maximised over real `g ≥ 0` at `3/α`." -/
theorem mul_exp_neg_le {α : ℝ} (hα : 0 < α) (g : ℝ) :
    g * Real.exp (-(α * g / 3)) ≤ 3 / (Real.exp 1 * α) := by
  have h := Real.add_one_le_exp (α * g / 3 - 1)
  rw [sub_add_cancel, Real.exp_sub] at h
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have hpos := Real.exp_pos (α * g / 3)
  have hpos₁ := Real.exp_pos 1
  rw [le_div_iff₀ hpos₁] at h
  have : g * (Real.exp (α * g / 3))⁻¹ * (Real.exp 1 * α) =
      3 * (α * g / 3 * Real.exp 1) * (Real.exp (α * g / 3))⁻¹ := by ring
  rw [this]
  calc _ ≤ 3 * Real.exp (α * g / 3) * (Real.exp (α * g / 3))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 3 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

variable [NeZero M]

open scoped Classical in
/-- "Expose the selector last. … At most `g` triples have a bad first unmarked trial, so the
conditional probability of selecting one is at most `g/M`." -/
theorem Pr_select_le (bad : Trial M → Prop) (marks marks' : Fin M → Fin 3) (sel' : Fin M) :
    expect (uniform (Fin M)) (fun sel =>
      if bad (selectTrial marks marks' sel sel') then (1 : ℝ) else 0) ≤
        (Finset.univ.filter bad).card / M := by
  rw [expect_uniform, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_boole]
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun sel => selectTrial marks marks' sel sel') (fun sel hsel => ?_) fun a _ b _ hab => ?_)
  · simpa using hsel
  · exact add_right_cancel (congrArg Prod.fst hab)

/-- **Lemma 6.3** (selecting a false account), together with the bound for a good comparison.

`detect t x` says that the audit of trial `t` with draw `x` catches the opponent, `bad` is the set
of bad trials, and `fail t y` says that the comparison in trial `t` with draw `y` goes wrong. "The
probability of reaching the comparison and selecting a bad trial is at most `9/(eαT)`", where
`T = 3M`. A good trial is selected and then fails with probability at most `β`, because "the
comparison seed has not been conditioned on any audit outcome". -/
theorem Pr_select_failure_le (detect : Trial M → X → Prop) (bad : Trial M → Prop)
    (fail : Trial M → Y → Prop) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hbad : ∀ t, bad t → α ≤ Pr (uniform X) {x | detect t x})
    (hgood : ∀ t, ¬bad t → Pr (uniform Y) {y | fail t y} ≤ β)
    (marks' : Fin M → Fin 3) (sel' : Fin M) :
    Pr (uniform (Draw M X Y)) {ω | (∀ h, ¬detect (h, ω.1 h) (ω.2.2.1 (h, ω.1 h))) ∧
      fail (selectTrial ω.1 marks' ω.2.1 sel') (ω.2.2.2 (selectTrial ω.1 marks' ω.2.1 sel'))} ≤
        β + 9 / (Real.exp 1 * α * (3 * M : ℕ)) := by
  classical
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let A : Set (Draw M X Y) := {ω | ¬bad (selectTrial ω.1 marks' ω.2.1 sel') ∧
    fail (selectTrial ω.1 marks' ω.2.1 sel') (ω.2.2.2 (selectTrial ω.1 marks' ω.2.1 sel'))}
  let B : Set (Draw M X Y) := {ω | (∀ h, ¬detect (h, ω.1 h) (ω.2.2.1 (h, ω.1 h))) ∧
    bad (selectTrial ω.1 marks' ω.2.1 sel')}
  have hA : Pr (uniform (Draw M X Y)) A ≤ β := by
    rw [Pr_eq_expect]
    simp only [expect_uniform_prod]
    refine expect_le _ fun marks => expect_le _ fun sel => expect_le _ fun x => ?_
    by_cases hb : bad (selectTrial marks marks' sel sel')
    · refine (congrArg (expect _) (funext fun y => ite_eq_right fun h => h.1 hb)).trans_le ?_
      rwa [expect_const]
    · refine le_trans (le_of_eq ?_) (hgood _ hb)
      rw [Pr_eq_expect, uniform_pi]
      refine Eq.trans (congrArg (expect _) (funext fun y => ?_))
        (expect_independent_eval (fun _ : Trial M => uniform Y) (selectTrial marks marks' sel sel')
          fun y => if y ∈ {y | fail (selectTrial marks marks' sel sel') y} then (1 : ℝ) else 0)
      exact if_congr (and_iff_right hb) rfl rfl
  have hB : Pr (uniform (Draw M X Y)) B ≤ 9 / (Real.exp 1 * α * (3 * M : ℕ)) := by
    rw [Pr_eq_expect]
    simp only [expect_uniform_prod]
    let no (marks : Fin M → Fin 3) (x : Trial M → X) : ℝ :=
      if ∀ h, ¬detect (h, marks h) (x (h, marks h)) then 1 else 0
    have hno₀ (marks x) : 0 ≤ no marks x := by simp only [no]; split_ifs <;> norm_num
    let g : ℝ := (Finset.univ.filter bad).card
    have h₁ (marks : Fin M → Fin 3) : expect (uniform (Fin M)) (fun sel =>
        expect (uniform (Trial M → X)) fun x => expect (uniform (Trial M → Y)) fun y =>
          if (marks, sel, x, y) ∈ B then (1 : ℝ) else 0) ≤
            g / M * expect (uniform (Trial M → X)) (no marks) := by
      rw [← expect_const_mul, expect_comm]
      refine expect_mono _ fun x => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Pr_select_le bad marks marks' sel')
        (hno₀ marks x))
      rw [mul_comm, ← expect_const_mul]
      refine congrArg (expect _) (funext fun sel => ?_)
      refine Eq.trans ?_ (expect_const (uniform (Trial M → Y)) _)
      refine congrArg (expect _) (funext fun y => ?_)
      change (if (∀ h, ¬detect (h, marks h) (x (h, marks h))) ∧
        bad (selectTrial marks marks' sel sel') then (1 : ℝ) else 0) = _
      simp only [no]
      by_cases ha : ∀ h, ¬detect (h, marks h) (x (h, marks h)) <;>
        by_cases hb : bad (selectTrial marks marks' sel sel') <;> simp [ha, hb]
    refine (expect_mono _ h₁).trans ?_
    rw [expect_const_mul]
    refine (mul_le_mul_of_nonneg_left (expect_no_detection_le detect bad hbad)
      (by positivity)).trans ?_
    have h := mul_exp_neg_le hα g
    calc g / M * Real.exp (-(α * g / 3)) = g * Real.exp (-(α * g / 3)) / M := by ring
      _ ≤ 3 / (Real.exp 1 * α) / M := div_le_div_of_nonneg_right h hM.le
      _ = _ := by push_cast; field_simp; ring
  refine (Pr_mono _ fun ω hω => ?_).trans ((Pr_union_le _ A B).trans (add_le_add hA hB))
  by_cases hb : bad (selectTrial ω.1 marks' ω.2.1 sel')
  · exact .inr ⟨hω.1, hb⟩
  · exact .inl ⟨hb, hω.2⟩

end Lemma

end TrulyConcurrentDebate
