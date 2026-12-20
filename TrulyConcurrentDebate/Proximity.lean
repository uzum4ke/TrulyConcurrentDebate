module

public import TrulyConcurrentDebate.Table
public import TrulyConcurrentDebate.PublicBound

/-!
# Testing an implicit table

The test of Proposition 5.3 as an object, its repetition, and Lemma 5.4. That such tests exist is
proved in `UniformTest.lean` and `CircuitTest.lean`, from the theorem cited in `CitedPCPP.lean`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Proposition 5.3 -/

/-- The test of Proposition 5.3 for words indexed by `ι`. It makes `q` nonadaptive probes, each at a
position of the word or an address of the proof. The addresses of the proof are numbered up to
`last`, so that there is always at least one legal address. -/
structure ProximityTest (ι : Type) [Fintype ι] (valid : (ι → Bool) → Prop) (δ : ℝ) (q : ℕ) where
  /-- The number of bits of a tape. -/
  tape : ℕ
  /-- The last address of the proof. -/
  last : ℕ
  /-- "The addresses and the acceptance predicate" depend on the tape alone. -/
  probe : Word tape → Fin q → ι ⊕ Fin (last + 1)
  accept : Word tape → Word q → Bool
  /-- The canonical proof. -/
  canonical : (ι → Bool) → Fin (last + 1) → Bool
  /-- "If `K(W) = 1`, a proof `P` … passes on every tape." -/
  complete : ∀ W, valid W → ∀ ρ,
    accept ρ (fun k => Sum.elim W (canonical W) (probe ρ k)) = true
  /-- "If `W` has relative distance greater than `δ` from every satisfying word, every proof is
  rejected with probability at least `1/2`." -/
  sound : ∀ W, (∀ W', valid W' → δ < relDist W W') → ∀ P : Fin (last + 1) → Bool,
    1 / 2 ≤ Pr (uniform (Word tape)) {ρ | accept ρ (fun k => Sum.elim W P (probe ρ k)) = false}

/-- "Repeat independently a constant number of times, requiring all tests to pass." If a single test
accepts with probability at most `1 − β`, then `t` of them all accept with probability at most
`(1 − β)^t`. -/
theorem one_sub_pow_le_Pr {r t : ℕ} {β : ℝ} (reject : Set (Word r))
    (h : β ≤ Pr (uniform (Word r)) reject) :
    1 - (1 - β) ^ t ≤ Pr (uniform (Word (t * r)))
      {ρ | ∃ i : Fin t, (fun j => ρ (finProdFinEquiv (i, j))) ∈ reject} := by
  classical
  let e : Word (t * r) ≃ (Fin t → Word r) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have he (ρ : Word (t * r)) (i : Fin t) : e ρ i = fun j => ρ (finProdFinEquiv (i, j)) := rfl
  have hcompl : Pr (uniform (Word (t * r)))
      {ρ | ∃ i : Fin t, (fun j => ρ (finProdFinEquiv (i, j))) ∈ reject}ᶜ ≤ (1 - β) ^ t := by
    rw [Pr_eq_expect]
    have hprod (ρ : Word (t * r)) : (if ρ ∈ {ρ : Word (t * r) | ∃ i : Fin t,
        (fun j => ρ (finProdFinEquiv (i, j))) ∈ reject}ᶜ then (1 : ℝ) else 0) =
          ∏ i, if e ρ i ∈ rejectᶜ then (1 : ℝ) else 0 := by
      by_cases hρ : ∃ i : Fin t, (fun j => ρ (finProdFinEquiv (i, j))) ∈ reject
      · obtain ⟨i, hi⟩ := hρ
        rw [ite_eq_right fun h => h ⟨i, hi⟩]
        refine (Finset.prod_eq_zero (f := fun i => if e ρ i ∈ rejectᶜ then (1 : ℝ) else 0)
          (Finset.mem_univ i) (ite_eq_right fun h => h hi)).symm
      · rw [ite_eq_left (by exact hρ)]
        exact (Finset.prod_eq_one (f := fun i => if e ρ i ∈ rejectᶜ then (1 : ℝ) else 0)
          fun i _ => ite_eq_left fun h => hρ ⟨i, h⟩).symm
    simp only [hprod]
    rw [expect_uniform_equiv e fun w => ∏ i, if w i ∈ rejectᶜ then (1 : ℝ) else 0, uniform_pi,
      expect_prod_eq_pow (uniform (Word r)) fun ρ => if ρ ∈ rejectᶜ then (1 : ℝ) else 0,
      Fintype.card_fin, ← Pr_eq_expect, Pr_compl]
    have := Pr_le_one (uniform (Word r)) reject
    exact pow_le_pow_left₀ (by linarith) (by linarith) t
  rw [Pr_compl] at hcompl
  linarith

namespace ProximityTest

variable {ι : Type} [Fintype ι] {valid : (ι → Bool) → Prop} {δ : ℝ} {q : ℕ}

/-- The test for words whose positions are named differently. -/
def congr {κ : Type} [Fintype κ] {valid' : (κ → Bool) → Prop} (Q : ProximityTest κ valid' δ q)
    (e : ι ≃ κ) (h : ∀ W, valid' W ↔ valid (W ∘ e)) : ProximityTest ι valid δ q where
  tape := Q.tape
  last := Q.last
  probe ρ k := (Q.probe ρ k).map e.symm id
  accept := Q.accept
  canonical W := Q.canonical (W ∘ e.symm)
  complete W hW ρ := by
    refine Eq.trans (congrArg (Q.accept ρ) (funext fun k => ?_))
      (Q.complete (W ∘ e.symm) ((h _).mpr (by simpa [Function.comp_assoc] using hW)) ρ)
    cases Q.probe ρ k <;> rfl
  sound W hW P := by
    refine (Q.sound (W ∘ e.symm) (fun W' hW' => ?_) P).trans_eq
      (congrArg (Pr _) (Set.ext fun ρ => ?_))
    · have := hW (W' ∘ e) ((h W').mp hW')
      rwa [← relDist_comp e.symm, Function.comp_assoc W' e, Equiv.self_comp_symm,
        Function.comp_id] at this
    · refine iff_of_eq (congrArg (Q.accept ρ · = false) (funext fun k => ?_))
      cases Q.probe ρ k <;> rfl

/-! ### Lemma 5.4, a hidden coordinate -/

variable (Q : ProximityTest ι valid δ q)

/-- "Check acceptance of `D(ρ)` and compare its `k`-th bit with the actual answer." The respondent
with table `W`, proof `P` and answer vectors `D` is caught on tape `ρ` at coordinate `k`. -/
def Catches (W : ι → Bool) (P : Fin (Q.last + 1) → Bool) (D : Word Q.tape → Word q)
    (ρ : Word Q.tape) (k : Fin q) : Prop :=
  Q.accept ρ (D ρ) = false ∨ D ρ k ≠ Sum.elim W P (Q.probe ρ k)

/-- **Lemma 5.4**. "If `W` is farther than `δ` from all valid tables, this catches the respondent
with probability at least `α = 1/(2q)`." -/
theorem le_Pr_catches [NeZero q] {W : ι → Bool} (hW : ∀ W', valid W' → δ < relDist W W')
    (P : Fin (Q.last + 1) → Bool) (D : Word Q.tape → Word q) :
    1 / (2 * q : ℝ) ≤
      Pr (uniform (Word Q.tape × Fin q)) {x | Q.Catches W P D x.1 x.2} := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsound := Q.sound W hW P
  rw [Pr_eq_expect] at hsound ⊢
  rw [expect_uniform_prod]
  calc 1 / (2 * q : ℝ) = 1 / q * (1 / 2) := by rw [one_div_mul_one_div, mul_comm]
    _ ≤ 1 / q * _ := mul_le_mul_of_nonneg_left hsound (by positivity)
    _ = _ := (expect_const_mul _ _ _).symm
    _ ≤ _ := expect_mono _ fun ρ => ?_
  by_cases hρ : Q.accept ρ (fun k => Sum.elim W P (Q.probe ρ k)) = false
  · rw [ite_eq_left (by exact hρ), mul_one]
    by_cases hD : Q.accept ρ (D ρ) = false
    · refine le_of_le_of_eq ?_ (Eq.symm ((congrArg (expect _) (funext fun k =>
        ite_eq_left (Or.inl hD))).trans (expect_const _ 1)))
      rw [div_le_one hq]
      exact_mod_cast NeZero.one_le
    · obtain ⟨k, hk⟩ : ∃ k, D ρ k ≠ Sum.elim W P (Q.probe ρ k) := by
        by_contra hcontra
        push Not at hcontra
        exact hD ((congrArg (Q.accept ρ) (funext hcontra)).trans hρ)
      rw [expect_uniform, Fintype.card_fin]
      refine div_le_div_of_nonneg_right ?_ hq.le
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => by split_ifs <;> norm_num)
        (Finset.mem_univ k))
      exact (ite_eq_left (Or.inr hk)).symm
  · rw [ite_eq_right (by exact hρ), mul_zero]
    exact expect_nonneg _ fun k => by split_ifs <;> norm_num

/-- **Lemma 5.4**, last sentence. "A valid table, its canonical proof and the actual answer vectors
pass every such check." -/
theorem not_catches {W : ι → Bool} (hW : valid W) (ρ : Word Q.tape) (k : Fin q) :
    ¬Q.Catches W (Q.canonical W)
      (fun ρ k => Sum.elim W (Q.canonical W) (Q.probe ρ k)) ρ k := by
  rintro (h | h)
  · rw [Q.complete W hW ρ] at h
    cases h
  · exact h rfl

end ProximityTest

end TrulyConcurrentDebate
