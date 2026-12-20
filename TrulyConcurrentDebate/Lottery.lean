module

public import TrulyConcurrentDebate.GameValue
public import TrulyConcurrentDebate.Layers
public import Mathlib.Data.Nat.Log

/-!
# Public lotteries and private terminal randomness

Appendix B. Every public game with lotteries and a randomised judge is close to a mixture of games
without chance moves, in the same number of rounds. One of them keeps at least half the layer gap.
-/

@[expose] public section

open Real

namespace TrulyConcurrentDebate

/-- A public game without chance moves, whose terminal rule at each play is an element of `Λ`. -/
structure BasicGame (Λ : Type) (r : ℕ) where
  /-- The debate. -/
  debate : PublicDebate r
  isBasic : debate.IsBasic
  /-- The terminal rule, which depends on the play but not on the record. -/
  judge : debate.Path → Λ

namespace BasicGame

variable {Λ X : Type} {r : ℕ}

/-- The value when the rule `t` pays `ev x t` on the input `x`. -/
noncomputable def value (G : BasicGame Λ r) (ev : X → Λ → ℝ) (x : X) : ℝ :=
  G.debate.gameValue fun h => ev x (G.judge h)

end BasicGame

namespace PublicDebate

/-- The list length `K = ⌈((n+1) ln 2 + 1)/(2β²)⌉` of Appendix B. -/
noncomputable abbrev drawCount (n : ℕ) (β : ℝ) : ℕ := listLength n β

/-- Steps 2 to 4 of Appendix B. The value is within `rβ` of a mixture of values of games without
chance moves. "Group each later lottery with the preceding action pair, including the terminal
judge's tape after the final pair", replace its law by a list of `K` outcomes, and let the sum of
two residues choose from the list. Lotteries before the first move remain as the mixture. -/
theorem exists_mixture {Λ : Type} [Finite Λ] {n : ℕ} {ev : Word n → Λ → ℝ}
    (hev : ∀ z t, 0 ≤ ev z t ∧ ev z t ≤ 1) {β : ℝ} (hβ : 0 < β) {M : ℕ} : {r : ℕ} →
    (D : PublicDebate r) → D.MenusLE M → (J : D.Path → PMF Λ) →
      ∃ (Ω : Type) (_ : Finite Ω) (law : PMF Ω) (G : Ω → BasicGame Λ r),
        (∀ ω, (G ω).debate.MenusLE (M * drawCount n β)) ∧
        ∀ z, |D.gameValue (fun h => expect (J h) (ev z)) -
          expect law fun ω => (G ω).value ev z| ≤ r * β
  | r, stop, _, J => ⟨Λ, inferInstance, J (), fun t => ⟨stop, trivial, fun _ => t⟩,
      fun _ => trivial, fun z => by
        have h : stop.gameValue (r := r) (fun h => expect (J h) (ev z)) -
            expect (J ()) (fun t => (BasicGame.mk (stop (r := r)) trivial fun _ => t).value ev z) =
              0 := sub_self _
        rw [h, abs_zero]
        positivity⟩
  | _, round (r := r) A C next, hM, J => by
    have hK := listLength_pos n hβ
    have : NeZero (drawCount n β) := ⟨hK.ne'⟩
    choose Ω hΩ law G hG hclose using fun a b =>
      exists_mixture hev hβ (next a b) (hM.2.2 a b) fun h => J ⟨a, b, h⟩
    have hval (a b) (ω : Ω a b) (z : Word n) : 0 ≤ (G a b ω).value ev z ∧
        (G a b ω).value ev z ≤ 1 := gameValue_mem _ fun h => hev z _
    have hlist (a : A) (b : C) : ∃ w : Fin (drawCount n β) → Ω a b, ∀ z,
        |expect (law a b) (fun ω => (G a b ω).value ev z) -
          (∑ i, (G a b (w i)).value ev z) / drawCount n β| ≤ β := by
      obtain ⟨w, hw⟩ := exists_list (law a b)
        (g := fun (c : Word n × Bool) ω =>
          if c.2 then (G a b ω).value ev c.1 else 1 - (G a b ω).value ev c.1)
        (fun c ω => by
          have := hval a b ω c.1
          split_ifs <;> linarith)
        (fun c ω => by
          have := hval a b ω c.1
          split_ifs <;> linarith)
        hβ hK (by
          refine le_trans (le_of_eq (congrArg log ?_)) (log_two_pow_le_listLength n hβ)
          simp [pow_succ])
      refine ⟨w, fun z => ?_⟩
      have h₁ := hw (z, true)
      have h₂ := hw (z, false)
      simp only [ite_true, Bool.false_eq_true, ite_false, expect_const_sub,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_div] at h₁ h₂
      rw [div_self (Nat.cast_ne_zero.mpr hK.ne')] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    choose w hw using hlist
    let G' : BasicGame Λ (r + 1) :=
      ⟨round (A × Fin (drawCount n β)) (C × Fin (drawCount n β))
          fun x y => (G x.1 y.1 (w x.1 y.1 (x.2 + y.2))).debate,
        fun x y => (G x.1 y.1 (w x.1 y.1 (x.2 + y.2))).isBasic,
        fun h => (G h.1.1 h.2.1.1 (w h.1.1 h.2.1.1 (h.1.2 + h.2.1.2))).judge h.2.2⟩
    have hG' (z : Word n) : G'.value ev z =
        matrixValue fun a b => (∑ i, (G a b (w a b i)).value ev z) / drawCount n β :=
      matrixValue_residues fun a b i => (G a b (w a b i)).value ev z
    refine ⟨Unit, inferInstance, PMF.pure (), fun _ => G', fun _ => ⟨?_, ?_, fun x y => hG _ _ _⟩,
      fun z => ?_⟩
    · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hM.1
    · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hM.2.1
    · rw [expect_pure, hG']
      refine abs_matrixValue_sub_le fun a b => ?_
      refine (abs_sub_le _ _ _).trans ((add_le_add (hclose a b z) (hw a b z)).trans_eq ?_)
      push_cast
      ring
  | r, lottery Ω law next, hM, J => by
    choose Ω' hΩ' law' G hG hclose using fun ω =>
      exists_mixture hev hβ (next ω) (hM ω) fun h => J ⟨ω, h⟩
    refine ⟨Σ ω, Ω' ω, inferInstance, law.bind fun ω => (law' ω).map (Sigma.mk ω),
      fun x => G x.1 x.2, fun x => hG _ _, fun z => ?_⟩
    rw [expect_bind]
    simp only [expect_map]
    change |expect law _ - _| ≤ _
    rw [← expect_sub]
    exact (abs_expect_le law _).trans (expect_le law fun ω => hclose ω z)

/-- **Appendix B**. A public game of cost `B` in at most `r ≥ 1` rounds with layer gap at least
`γ`, possibly with public lotteries and a judge that draws privately, is replaced by one without
chance moves and with a deterministic judge. It has at most `r` rounds and the same number of reads,
its layer gap is at least `γ/2`, and it sends at most `2r(B + 1 + ⌈log K⌉)` bits, where
`K = ⌈((n+1) ln 2 + 1)/(2β²)⌉` and `β = γ/(4r)`. -/
theorem exists_basicGame {r n Q : ℕ} (hr : 1 ≤ r) (D : PublicDebate r)
    (J : ReadingJudge D.Path n Q) (E : D.PaidBits) {γ : ℝ} (hγ : 0 < γ)
    (hgap : γ ≤ layerGap (D.readingProtocol J).value) :
    ∃ G : BasicGame (ReadTree n Bool Q) r,
      G.debate.MenusLE (2 ^ (E.cost + 1) * drawCount n (γ / (4 * r))) ∧
      γ / 2 ≤ layerGap (G.value fun z t => bit (t.eval z)) ∧
      ∃ E' : G.debate.PaidBits,
        E'.cost ≤ 2 * r * (E.cost + 1 + Nat.clog 2 (drawCount n (γ / (4 * r)))) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hβ : 0 < γ / (4 * r) := by positivity
  obtain ⟨Ω, hΩ, law, G, hG, hclose⟩ := exists_mixture
    (ev := fun (z : Word n) (t : ReadTree n Bool Q) => bit (t.eval z))
    (fun z t => by cases t.eval z <;> simp) hβ D E.menusLE J
  simp only [← value_readingProtocol] at hclose
  -- The signed difference of the layer means is linear in the mixture.
  set V := (D.readingProtocol J).value
  let mean (ω : Ω) (k : ℕ) : ℝ := layerMean k ((G ω).value fun z t => bit (t.eval z))
  have hsigned (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hsgn : γ ≤ s * (layerMean (mid n) V - layerMean (mid n - 1) V)) :
      ∃ ω, γ / 2 ≤ s * (mean ω (mid n) - mean ω (mid n - 1)) := by
    obtain ⟨ω, hω⟩ := exists_le_expect law fun ω => s * (mean ω (mid n) - mean ω (mid n - 1))
    refine ⟨ω, le_trans ?_ hω⟩
    rw [expect_const_mul, expect_sub, ← layerMean_expect, ← layerMean_expect]
    have h₁ := abs_le.mp (layerMean_mem_of_close (k := mid n) mid_le hclose)
    have h₂ := abs_le.mp (layerMean_mem_of_close (k := mid n - 1)
      ((Nat.sub_le _ _).trans mid_le) hclose)
    have hrβ : r * (γ / (4 * r)) = γ / 4 := by field_simp
    rw [hrβ] at h₁ h₂
    rcases hs with rfl | rfl <;> linarith
  obtain ⟨ω, hω⟩ : ∃ ω, γ / 2 ≤ layerGap ((G ω).value fun z t => bit (t.eval z)) := by
    rcases abs_cases (layerMean (mid n) V - layerMean (mid n - 1) V) with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨ω, hω⟩ := hsigned 1 (.inl rfl) (by rw [one_mul, ← h]; exact hgap)
      exact ⟨ω, hω.trans (by rw [one_mul]; exact le_abs_self _)⟩
    · obtain ⟨ω, hω⟩ := hsigned (-1) (.inr rfl) (by rw [neg_one_mul, ← h]; exact hgap)
      exact ⟨ω, hω.trans (by rw [neg_one_mul]; exact neg_le_abs _)⟩
  refine ⟨G ω, hG ω, hω, (G ω).debate.fixedFields, maxLength_le fun h => ?_⟩
  refine length_fieldBits_le _ ((hG ω).mono ?_) h
  rw [pow_add 2 (E.cost + 1)]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _)

end PublicDebate

end TrulyConcurrentDebate
