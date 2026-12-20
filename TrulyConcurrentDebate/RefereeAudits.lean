module

public import TrulyConcurrentDebate.Trials

/-!
# Audits by a referee

The parts of the proof of Theorem 8.8 that its two constructions share. A referee routes every
audit itself, so only a respondent can fail one. "Choose a uniform private `J ∈ [T]`. In every
other trial independently audit each team by" Lemma 5.4, "routing the probe as in" Construction
6.1.
The error is then at most the error `β` of a good comparison plus `1/(αT)`.

The tables have the zero shift. They are formats whose shift has no bits, so that the shift of a
valid table is forced.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### The zero shift -/

/-- The zero seed is the identity for `shiftSeed`. -/
@[simp] theorem shiftSeed_zero {m : ℕ} (s : Word m) : shiftSeed s (fun _ => false) = s :=
  funext fun _ => Bool.xor_false _

/-- The raw fields of a format at the zero shift, as a format whose shift has no bits. -/
def zeroShift {N m n : ℕ} {T : Type} (raw : Word m → T → Word N → Word n) :
    Word 0 → T → Word N → Word n :=
  fun _ => raw fun _ => false

theorem SimpleFields.zeroShift {N m n d : ℕ} {T : Type} {raw : Word m → T → Word N → Word n}
    (h : SimpleFields raw d) : SimpleFields (zeroShift raw) d :=
  ⟨fun _ => h.depth _, fun _ => h.reads _⟩

/-! ### Routing by the referee -/

namespace TestedTable

variable {N m n q : ℕ} {Row : Type} [Fintype Row] {g : Word N → Bool} {δ : ℝ}
  (G : TestedTable N m n q Row g δ) [Inhabited Row]

/-- The draw for an audit, "a fresh independent uniform tape and coordinate". -/
abbrev AuditDraw := G.Tape × Fin q

/-- The row address sent to the data copy in an audit, the row of the probe, or a default. -/
def auditRow (x : G.AuditDraw) : Row :=
  match G.test.probe x.1 x.2 with
  | .inl w => w.1
  | .inr _ => default

/-- The proof address sent to the proof copy in an audit, the address of the probe, or a default.
-/
def auditAddress (x : G.AuditDraw) : G.Address :=
  match G.test.probe x.1 x.2 with
  | .inl _ => 0
  | .inr d => d

/-- The audit as an exchange, with the replies `u`, `b` and `D` to the routed questions. -/
def auditExchange (x : G.AuditDraw) (u : Word n) (b : Bool) (D : Word q) : G.Exchange where
  row := G.auditRow x
  address := G.auditAddress x
  tape := x.1
  raw := u
  bit := b
  vector := D

/-- The referee routes every audit. -/
theorem routed_auditExchange (x : G.AuditDraw) (u : Word n) (b : Bool) (D : Word q) :
    (G.auditExchange x u b D).Routed x.2 := by
  change (match G.test.probe x.1 x.2 with
    | .inl w => G.auditRow x = w.1
    | .inr d => G.auditAddress x = d)
  unfold auditRow auditAddress
  rcases G.test.probe x.1 x.2 with w | d <;> rfl

/-- "Failure of acceptance or agreement is the respondent's fault." An audit fails exactly when the
test of Lemma 5.4 catches the respondent with raw fields `R`, proof `P` and vectors `D`. -/
theorem passes_auditExchange_iff (x : G.AuditDraw) (b : Bool) (σ : Word m) (R : Row → Word n)
    (P : G.Address → Bool) (D : G.Tape → Word q) :
    (G.auditExchange x (R (G.auditRow x)) (P (G.auditAddress x)) (D x.1)).Passes b σ x.2 ↔
      ¬G.test.Catches (table G.code b σ R) P D x.1 x.2 := by
  rw [Exchange.Passes, ProximityTest.Catches, not_or, Bool.not_eq_false, not_not]
  refine and_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
  change (match G.test.probe x.1 x.2 with
    | .inl w => G.code.enc (rowBits b σ (R (G.auditRow x))) w.2
    | .inr _ => P (G.auditAddress x)) = Sum.elim (table G.code b σ R) P (G.test.probe x.1 x.2)
  unfold auditRow auditAddress
  rcases G.test.probe x.1 x.2 with w | d <;> rfl

/-- "Honest replies pass all audits." -/
theorem passes_auditExchange_valid (x : G.AuditDraw) (z : Word N) (σ : Word m) :
    (G.auditExchange x (G.raw σ (G.auditRow x) z)
      (G.test.canonical (table G.code (g z) σ fun r => G.raw σ r z) (G.auditAddress x))
      (fun k => Sum.elim (table G.code (g z) σ fun r => G.raw σ r z)
        (G.test.canonical (table G.code (g z) σ fun r => G.raw σ r z)) (G.test.probe x.1 k))).Passes
      (g z) σ x.2 :=
  (G.passes_auditExchange_iff x (g z) σ (fun r => G.raw σ r z) _
    (fun ρ k => Sum.elim (table G.code (g z) σ fun r => G.raw σ r z)
      (G.test.canonical (table G.code (g z) σ fun r => G.raw σ r z)) (G.test.probe ρ k))).mpr
    (G.test.not_catches ⟨z, σ, rfl⟩ _ _)

end TestedTable

/-! ### The error of a uniform private comparison trial -/

/-- "`g/T (1−α)^{g−1} ≤ 1/T ∑_{j=0}^{g−1} (1−α)^j ≤ 1/(αT)`." -/
theorem mul_one_sub_pow_le {α : ℝ} (h₀ : 0 < α) (h₁ : α ≤ 1) (g : ℕ) :
    g * (1 - α) ^ (g - 1) ≤ 1 / α := by
  have hs : (g : ℝ) * (1 - α) ^ (g - 1) ≤ ∑ j ∈ Finset.range g, (1 - α) ^ j := by
    have := Finset.card_nsmul_le_sum (Finset.range g) (fun j => (1 - α) ^ j) ((1 - α) ^ (g - 1))
      fun j hj => pow_le_pow_of_le_one (by linarith) (by linarith)
        (by rw [Finset.mem_range] at hj; omega)
    simpa using this
  have hg := geom_sum_mul (1 - α) g
  have hpow : 0 ≤ (1 - α) ^ g := pow_nonneg (by linarith) g
  rw [le_div_iff₀ h₀]
  nlinarith [mul_le_mul_of_nonneg_right hs h₀.le]

/-- The probability under a uniform function that one of its values lies in a set. -/
theorem Pr_uniform_eval {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (i : ι)
    (s : Set X) : Pr (uniform (ι → X)) {x | x i ∈ s} = Pr (uniform X) s := by
  classical
  rw [Pr_eq_expect, Pr_eq_expect, uniform_pi]
  refine Eq.trans (congrArg (expect _) (funext fun x => if_congr Iff.rfl rfl rfl))
    (expect_independent_eval (fun _ : ι => uniform X) i fun x => if x ∈ s then (1 : ℝ) else 0)

section Referee

variable {T : ℕ} {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

open scoped Classical in
/-- "The other `g−1` bad tables are tested independently." The audits outside the trial `J` all
miss with the product of the probabilities of a miss. -/
theorem expect_no_detection_except (detect : Fin T → X → Prop) (J : Fin T) :
    expect (uniform (Fin T → X)) (fun x =>
      if ∀ t, t ≠ J → ¬detect t (x t) then (1 : ℝ) else 0) =
        ∏ t, if t = J then 1 else 1 - Pr (uniform X) {x | detect t x} := by
  let φ (t : Fin T) (x : X) : ℝ := if t ≠ J ∧ detect t x then 0 else 1
  have hφ (x : Fin T → X) : (if ∀ t, t ≠ J → ¬detect t (x t) then (1 : ℝ) else 0) =
      ∏ t, φ t (x t) := by
    by_cases hx : ∀ t, t ≠ J → ¬detect t (x t)
    · rw [ite_eq_left hx]
      exact (Finset.prod_eq_one fun t _ => ite_eq_right fun h => hx t h.1 h.2).symm
    · rw [ite_eq_right hx]
      push Not at hx
      obtain ⟨t, ht, hd⟩ := hx
      exact (Finset.prod_eq_zero (f := fun t => φ t (x t)) (Finset.mem_univ t)
        (ite_eq_left ⟨ht, hd⟩)).symm
  simp only [hφ]
  rw [uniform_pi, expect_independent_prod (fun _ : Fin T => uniform X) φ]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t = J
  · rw [ite_eq_left ht, ← expect_const (uniform X) 1]
    exact congrArg (expect _) (funext fun x => ite_eq_right fun h => h.1 ht)
  · rw [ite_eq_right ht, Pr_eq_expect, ← expect_const_sub]
    refine congrArg (expect _) (funext fun x => ?_)
    by_cases hx : detect t x
    · rw [show φ t x = 0 from ite_eq_left ⟨ht, hx⟩, ite_eq_left (by exact hx), sub_self]
    · rw [show φ t x = 1 from ite_eq_right fun h => hx h.2, ite_eq_right (by exact hx),
        sub_zero]

open scoped Classical in
/-- If `J` is one of `g` bad trials, and each audit catches a bad trial with probability at least
`α`, then all audits outside `J` miss with probability at most `(1 − α)^{g−1}`. -/
theorem expect_no_detection_except_le (detect : Fin T → X → Prop) (bad : Fin T → Prop) {α : ℝ}
    (hbad : ∀ t, bad t → α ≤ Pr (uniform X) {x | detect t x}) {J : Fin T}
    (hJ : bad J) :
    expect (uniform (Fin T → X)) (fun x =>
      if ∀ t, t ≠ J → ¬detect t (x t) then (1 : ℝ) else 0) ≤
        (1 - α) ^ ((Finset.univ.filter bad).card - 1) := by
  rw [expect_no_detection_except]
  have hcard : (Finset.univ.filter fun t => t ≠ J ∧ bad t) = (Finset.univ.filter bad).erase J := by
    ext t
    simp [Finset.mem_erase]
  have hpow : (1 - α) ^ ((Finset.univ.filter bad).card - 1) =
      ∏ t, if t ≠ J ∧ bad t then 1 - α else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)]
  rw [hpow]
  refine Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_
  · split_ifs
    · exact zero_le_one
    · exact sub_nonneg.mpr (Pr_le_one _ _)
  · by_cases ht : t = J
    · rw [ite_eq_left ht, ite_eq_right fun h => h.1 ht]
    · rw [ite_eq_right ht]
      by_cases hb : bad t
      · rw [ite_eq_left ⟨ht, hb⟩]
        exact sub_le_sub_left (hbad t hb) 1
      · rw [ite_eq_right fun h => hb h.2]
        exact sub_le_self _ (Pr_nonneg _ _)

variable [NeZero T]

open scoped Classical in
/-- The error bound of Theorem 8.8 for a uniform private comparison trial `J` and independent
audits in the other trials. `detect t x` says that the audit of trial `t` with draw `x` catches
the opponent, `bad` is the set of bad trials, and `fail t y` says that the comparison in trial `t`
with draw `y` goes wrong. "If `g ≥ 1` trials are bad, the probability of reaching a bad comparison
is at most `1/(αT)`", and "for good `J`" the comparison errs with probability at most `β`. -/
theorem Pr_referee_failure_le (detect : Fin T → X → Prop) (bad : Fin T → Prop)
    (fail : Fin T → Y → Prop) {α β : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hβ : 0 ≤ β)
    (hbad : ∀ t, bad t → α ≤ Pr (uniform X) {x | detect t x})
    (hgood : ∀ t, ¬bad t → Pr (uniform Y) {y | fail t y} ≤ β) :
    Pr (uniform (Fin T × (Fin T → X) × Y))
      {ω | (∀ t, t ≠ ω.1 → ¬detect t (ω.2.1 t)) ∧ fail ω.1 ω.2.2} ≤ β + 1 / (α * T) := by
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  set g := (Finset.univ.filter bad).card with hg
  have hJ (J : Fin T) : expect (uniform ((Fin T → X) × Y)) (fun a =>
      if (∀ t, t ≠ J → ¬detect t (a.1 t)) ∧ fail J a.2 then (1 : ℝ) else 0) ≤
        if bad J then (1 - α) ^ (g - 1) else β := by
    rw [expect_uniform_prod]
    by_cases hb : bad J
    · rw [ite_eq_left hb]
      refine le_trans (expect_mono _ fun x => expect_le _ fun y => ?_)
        (expect_no_detection_except_le detect bad hbad hb)
      by_cases h : ∀ t, t ≠ J → ¬detect t (x t)
      · rw [ite_eq_left h]
        split_ifs <;> norm_num
      · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h]
    · rw [ite_eq_right hb]
      refine le_trans (expect_mono _ fun x => expect_mono _ fun y =>
        (?_ : _ ≤ if y ∈ {y | fail J y} then (1 : ℝ) else 0)) ?_
      · split_ifs with h₁ h₂ <;> first | exact (h₂ h₁.2).elim | norm_num
      · rw [expect_const, ← Pr_eq_expect]
        exact hgood J hb
  rw [Pr_eq_expect, expect_uniform_prod]
  refine (expect_mono _ fun J => le_trans (le_of_eq ?_) (hJ J)).trans ?_
  · exact congrArg (expect _) (funext fun a => if_congr Iff.rfl rfl rfl)
  rw [expect_uniform, Fintype.card_fin, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← hg]
  have hcard : ((Finset.univ.filter fun J : Fin T => ¬bad J).card : ℝ) ≤ T := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin T)
  have h₁ := mul_one_sub_pow_le hα hα₁ g
  have h₂ := mul_le_mul_of_nonneg_right hcard hβ
  rw [div_le_iff₀ hT]
  calc _ ≤ 1 / α + T * β := add_le_add h₁ h₂
    _ = (β + 1 / (α * T)) * T := by field_simp; ring

end Referee

end TrulyConcurrentDebate
