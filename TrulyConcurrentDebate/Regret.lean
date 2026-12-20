module

public import TrulyConcurrentDebate.Directional

/-!
# Incentives on a fixed record

Proposition 9.1. Advocate `+` is paid the verdict `J_z` and `−` its negative. The error of a
profile on one record is controlled by what the side with the correct answer could still gain.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- Advocate `i` supports the answer `b` when `i` is `+` and `b` is one, or `i` is `−` and `b` is
zero. This is the `i(z)` of Theorem 9.2, for `b = f(z)`. -/
abbrev Problem.side {N : ℕ} (f : Problem N) (z : f.promise) : Advocate :=
  Advocate.claiming (f.decision z)

namespace Protocol

variable {N : ℕ} (P : Protocol N) (z : Word N)

/-- The expected verdict when both sides play pure plans. -/
noncomputable def entry (p : P.Plan .pos) (q : P.Plan .neg) : ℝ :=
  expect (P.verdict z (Advocate.pair .pos p q)) bit

theorem entry_nonneg (p : P.Plan .pos) (q : P.Plan .neg) : 0 ≤ P.entry z p q :=
  le_expect _ fun b => by cases b <;> simp

theorem entry_le_one (p : P.Plan .pos) (q : P.Plan .neg) : P.entry z p q ≤ 1 :=
  expect_le _ fun b => by cases b <;> simp

theorem score_eq_entry (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.score z μ ν = expect μ fun p => expect ν fun q => P.entry z p q := P.score_eq z μ ν

/-- The best expected verdict that `+` can obtain against `ν`. -/
noncomputable def best (ν : PMF (P.Plan .neg)) : ℝ := ⨆ μ, P.score z μ ν

/-- The smallest expected verdict that `−` can obtain against `μ`. -/
noncomputable def worst (μ : PMF (P.Plan .pos)) : ℝ := ⨅ ν, P.score z μ ν

theorem isGreatest_best (ν : PMF (P.Plan .neg)) :
    IsGreatest (Set.range fun μ => P.score z μ ν) (P.best z ν) := by
  obtain ⟨w, hw⟩ := P.exists_isGreatest_score z ν
  rwa [best, iSup, hw.csSup_eq]

theorem isLeast_worst (μ : PMF (P.Plan .pos)) :
    IsLeast (Set.range fun ν => P.score z μ ν) (P.worst z μ) := by
  obtain ⟨w, hw⟩ := P.exists_isLeast_score z μ
  rwa [worst, iInf, hw.csInf_eq]

theorem score_le_best (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.score z μ ν ≤ P.best z ν := (P.isGreatest_best z ν).2 ⟨μ, rfl⟩

theorem worst_le_score (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.worst z μ ≤ P.score z μ ν := (P.isLeast_worst z μ).2 ⟨ν, rfl⟩

theorem value_le_best (ν : PMF (P.Plan .neg)) : P.value z ≤ P.best z ν := by
  obtain ⟨μ, -, -, -, h⟩ := P.exists_saddle_value z
  exact (h ν).trans (P.score_le_best z μ ν)

theorem worst_le_value (μ : PMF (P.Plan .pos)) : P.worst z μ ≤ P.value z := by
  obtain ⟨-, ν, -, h, -⟩ := P.exists_saddle_value z
  exact (P.worst_le_score z μ ν).trans (h μ)

variable {P z} in
/-- A fixed reply is best if no pure plan does better. -/
theorem best_eq {ν : PMF (P.Plan .neg)} {c : ℝ} (hle : ∀ p, expect ν (P.entry z p) ≤ c)
    (hc : ∃ p, expect ν (P.entry z p) = c) : P.best z ν = c := by
  refine (P.isGreatest_best z ν).unique ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := hc
    exact ⟨PMF.pure p, (P.score_eq_entry z _ _).trans ((expect_pure p _).trans hp)⟩
  · rintro _ ⟨μ, rfl⟩
    exact (P.score_eq_entry z _ _).trans_le (expect_le μ hle)

variable {P z} in
theorem best_le {ν : PMF (P.Plan .neg)} {c : ℝ} (hle : ∀ p, expect ν (P.entry z p) ≤ c) :
    P.best z ν ≤ c := by
  obtain ⟨⟨μ, hμ⟩, -⟩ := P.isGreatest_best z ν
  exact hμ.symm.trans_le ((P.score_eq_entry z _ _).trans_le (expect_le μ hle))

theorem score_eq_entry' (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    P.score z μ ν = expect ν fun q => expect μ fun p => P.entry z p q :=
  (P.score_eq_entry z μ ν).trans (expect_comm μ ν _)

variable {P z} in
theorem worst_eq {μ : PMF (P.Plan .pos)} {c : ℝ}
    (hle : ∀ q, c ≤ expect μ fun p => P.entry z p q)
    (hc : ∃ q, (expect μ fun p => P.entry z p q) = c) : P.worst z μ = c := by
  refine (P.isLeast_worst z μ).unique ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := hc
    exact ⟨PMF.pure q, (P.score_eq_entry' z _ _).trans ((expect_pure q _).trans hq)⟩
  · rintro _ ⟨ν, rfl⟩
    exact (le_expect ν hle).trans_eq (P.score_eq_entry' z _ _).symm

variable {P z} in
theorem le_worst {μ : PMF (P.Plan .pos)} {c : ℝ}
    (hle : ∀ q, c ≤ expect μ fun p => P.entry z p q) : c ≤ P.worst z μ := by
  obtain ⟨⟨ν, hν⟩, -⟩ := P.isLeast_worst z μ
  exact ((le_expect ν hle).trans_eq (P.score_eq_entry' z _ _).symm).trans_eq hν

/-- The expected payoff, `J_z` for `+` and `−J_z` for `−`. -/
noncomputable def payoff (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) : Advocate → ℝ
  | .pos => P.score z μ ν
  | .neg => -P.score z μ ν

/-- The gain `ρ_i`, "the largest increase in expected payoff owner `i` can obtain by a unilateral
deviation" (`gain_pos_isGreatest` and `gain_neg_isGreatest`). -/
noncomputable def gain (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) : Advocate → ℝ
  | .pos => P.best z ν - P.score z μ ν
  | .neg => P.score z μ ν - P.worst z μ

theorem gain_pos_isGreatest (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    IsGreatest (Set.range fun μ' => P.payoff z μ' ν .pos - P.payoff z μ ν .pos)
      (P.gain z μ ν .pos) := by
  obtain ⟨⟨μ', hμ'⟩, h⟩ := P.isGreatest_best z ν
  refine ⟨⟨μ', congrArg (· - P.score z μ ν) hμ'⟩, ?_⟩
  rintro _ ⟨μ'', rfl⟩
  exact sub_le_sub_right (h ⟨μ'', rfl⟩) _

theorem gain_neg_isGreatest (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    IsGreatest (Set.range fun ν' => P.payoff z μ ν' .neg - P.payoff z μ ν .neg)
      (P.gain z μ ν .neg) := by
  obtain ⟨⟨ν', hν'⟩, h⟩ := P.isLeast_worst z μ
  refine ⟨⟨ν', ?_⟩, ?_⟩
  · simp only [payoff, gain, ← hν']
    ring
  · rintro _ ⟨ν'', rfl⟩
    have := h ⟨ν'', rfl⟩
    simp only [payoff, gain] at this ⊢
    linarith

theorem gain_nonneg (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) (i : Advocate) :
    0 ≤ P.gain z μ ν i := by
  cases i
  · exact sub_nonneg.mpr (P.score_le_best z μ ν)
  · exact sub_nonneg.mpr (P.worst_le_score z μ ν)

/-- The probability of a wrong verdict is the distance of the expected verdict from the correct
one. -/
theorem Pr_ne_eq_abs (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) (b : Bool) :
    Pr (P.outcome z .pos μ ν) {v | v ≠ b} = |P.score z μ ν - bit b| := by
  have h₀ := P.score_nonneg z μ ν
  have h₁ := P.score_le_one z μ ν
  cases b
  · rw [Pr_ne_false, bit_false, sub_zero, abs_of_nonneg h₀, score]
  · rw [Pr_ne_true, bit_true, abs_sub_comm, abs_of_nonneg (by linarith), score]

variable {P z}

/-- **Proposition 9.1** (incentives on a fixed record). With the directional guarantee the error
of a profile is at most `ε + ρ_+` if `f(z) = 1` and at most `ε + ρ_−` if `f(z) = 0`. -/
theorem Directional.Pr_ne_le {f : Problem N} {ε : ℝ} (h : P.Directional f ε) (z : f.promise)
    (μ : PMF (P.Plan .pos)) (ν : PMF (P.Plan .neg)) :
    Pr (P.outcome z .pos μ ν) {v | v ≠ f.decision z} ≤ ε + P.gain z μ ν (f.side z) := by
  have hz := h z
  rw [Pr_ne_eq_abs, Problem.side]
  cases hb : f.decision z
  · have := (P.secures_neg_iff).mp (hz.2 hb)
    have := P.worst_le_value z μ
    rw [bit_false, sub_zero, abs_of_nonneg (P.score_nonneg z μ ν)]
    simp only [gain]
    linarith
  · have := (P.secures_pos_iff).mp (hz.1 hb)
    have := P.value_le_best z ν
    rw [bit_true, abs_sub_comm, abs_of_nonneg (by linarith [P.score_le_one z μ ν])]
    simp only [gain]
    linarith

/-- "A `ρ`-approximate Nash equilibrium, meaning a profile with both gains at most `ρ`, therefore
gives error at most `ε + ρ` on that record." -/
theorem Directional.Pr_ne_le_of_gain_le {f : Problem N} {ε ρ : ℝ} (h : P.Directional f ε)
    (z : f.promise) {μ : PMF (P.Plan .pos)} {ν : PMF (P.Plan .neg)}
    (hρ : ∀ i, P.gain z μ ν i ≤ ρ) :
    Pr (P.outcome z .pos μ ν) {v | v ≠ f.decision z} ≤ ε + ρ :=
  (h.Pr_ne_le z μ ν).trans (by linarith [hρ (f.side z)])

end Protocol

end TrulyConcurrentDebate
