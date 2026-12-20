module

public import TrulyConcurrentDebate.ConstraintGraph

/-!
# Cloning the copies

The last step of a round in the formalisation's proof of proximity. Each copy of an input bit gets
`K` clones: new vertices, each joined by one edge to the vertex of the copy, whose constraint asks
that the clone and the vertex hold the same bit. The copies move to the clones. Then every copy sits
at a leaf, a vertex with one edge, so that the next degree reduction leaves it alone, and with
enough clones there are about as many copies as edges.

An assignment of the new graph decodes to its restriction to the old vertices. A copy whose clone
disagrees with the old copy violates the edge of the clone, so the copies move by at most the
violations of the new graph. This step is the formalisation's own; Dinur does not treat proximity.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset

namespace CGraph

variable {V E A R : Type*} {m : ℕ} (G : CGraph V E A R m) (K : ℕ)

/-- **Cloning**: `K` clones of each copy, each joined to the vertex of the copy. -/
def clone : CGraph (V ⊕ Fin m × R × Fin K) (E ⊕ Fin m × R × Fin K) A (R × Fin K) m where
  src
    | .inl e => .inl (G.src e)
    | .inr c => .inr c
  tgt
    | .inl e => .inl (G.tgt e)
    | .inr c => .inl (G.slot (c.1, c.2.1))
  con
    | .inl e => G.con e
    | .inr c => fun a b => G.ext (c.1, c.2.1) a == G.ext (c.1, c.2.1) b
  slot j := .inr j
  ext j := G.ext (j.1, j.2.1)

theorem holds_clone_inl (σ' : V ⊕ Fin m × R × Fin K → A) (e : E) :
    (G.clone K).holds σ' (.inl e) = G.holds (σ' ∘ .inl) e := rfl

theorem clone_slot_injective : Function.Injective (G.clone K).slot := Sum.inr_injective

theorem clone_leaves [Fintype E] [Fintype R] [DecidableEq V] [DecidableEq R] :
    (G.clone K).Leaves := by
  intro j
  rw [card_eq_one]
  refine ⟨(.inr j, false), ?_⟩
  ext ⟨e, b⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  cases e <;> cases b <;> simp [endpt, clone]

variable [Fintype E] [Fintype R]

/-- The constraints of the old graph are among the new ones. -/
theorem card_mul_unsat_le (σ' : V ⊕ Fin m × R × Fin K → A) :
    Fintype.card E * G.unsat (σ' ∘ .inl) ≤
      (Fintype.card E + m * Fintype.card R * K) * (G.clone K).unsat σ' := by
  have h := prob_sum_mul fun e => !(G.clone K).holds σ' e
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc] at h
  have h₀ := prob_nonneg fun c : Fin m × R × Fin K => !(G.clone K).holds σ' (.inr c)
  unfold unsat
  rw [mul_comm, mul_comm (_ + _), h]
  simp only [holds_clone_inl]
  nlinarith [mul_nonneg h₀ (by positivity : (0 : ℝ) ≤ m * Fintype.card R * K)]

omit [Fintype E] in
/-- The copies move by at most the violated edges of the clones. -/
theorem dist_clone_le (σ' : V ⊕ Fin m × R × Fin K → A) (w : Fin m → Bool) :
    (G.clone K).dist σ' w ≤
      G.dist (σ' ∘ .inl) w + prob fun c : Fin m × R × Fin K => !(G.clone K).holds σ' (.inr c) := by
  unfold dist
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · rw [prob_eq_zero fun j => isEmptyElim j.2.2]
    exact add_nonneg (prob_nonneg _) (prob_nonneg _)
  rw [← prob_fst_snd_fst (γ := Fin K) fun j : Fin m × R =>
    G.ext j ((σ' ∘ .inl) (G.slot j)) != w j.1]
  refine (prob_mono fun j hj => ?_).trans (prob_or_le _ _)
  simp only [clone, holds, Function.comp_apply] at hj ⊢
  revert hj
  generalize G.ext (j.1, j.2.1) (σ' (.inr j)) = a
  generalize G.ext (j.1, j.2.1) (σ' (.inl (G.slot (j.1, j.2.1)))) = b
  generalize w j.1 = c
  cases a <;> cases b <;> cases c <;> decide

/-- **Soundness of cloning**: with between one and two clones' worth of edges per copy (or no
copies at all), the new graph violates at least a third of the old violations and the copies move
by at most twice the new violations. -/
theorem clone_step (hK : m * Fintype.card R * K = 0 ∨ Fintype.card E ≤ m * Fintype.card R * K)
    (hK' : m * Fintype.card R * K ≤ 2 * Fintype.card E) (σ' : V ⊕ Fin m × R × Fin K → A) :
    1 / 3 * min (G.unsat (σ' ∘ .inl)) 1 ≤ (G.clone K).unsat σ' ∧
      ∀ w, (G.clone K).dist σ' w ≤ G.dist (σ' ∘ .inl) w + 2 * (G.clone K).unsat σ' := by
  have hcard : (Fintype.card (Fin m × R × Fin K) : ℝ) = m * Fintype.card R * K := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  have hKr' : (m * Fintype.card R * K : ℝ) ≤ 2 * Fintype.card E := by exact_mod_cast hK'
  have h := G.card_mul_unsat_le K σ'
  have hu := G.unsat_nonneg (σ' ∘ .inl)
  have hu' := (G.clone K).unsat_nonneg σ'
  refine ⟨?_, fun w => (G.dist_clone_le K σ' w).trans ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card E) with hE | hE
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
      have : G.unsat (σ' ∘ .inl) = 0 := by
        unfold unsat prob
        simp
      rw [this, min_eq_left zero_le_one, mul_zero]
      exact hu'
    · have hE' : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
      nlinarith
  · gcongr
    -- the violated edges of the clones are among all the violated edges
    have hstar := prob_mul_card fun c : Fin m × R × Fin K => !(G.clone K).holds σ' (.inr c)
    have hall := prob_mul_card fun e => !(G.clone K).holds σ' e
    rw [card_filter_sum, Fintype.card_sum, Nat.cast_add, hcard] at hall
    rw [hcard] at hstar
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ m * Fintype.card R * K) with h0 | h0
    · have hp : prob (fun c : Fin m × R × Fin K => !(G.clone K).holds σ' (.inr c)) = 0 := by
        unfold prob
        rw [hcard, ← h0, div_zero]
      rw [hp]
      exact mul_nonneg zero_le_two hu'
    have hKr : (Fintype.card E : ℝ) ≤ m * Fintype.card R * K := by
      rcases hK with hK | hK
      · exact absurd (by exact_mod_cast hK) h0.ne'
      · exact_mod_cast hK
    have hle : prob (fun c : Fin m × R × Fin K => !(G.clone K).holds σ' (.inr c)) *
        (m * Fintype.card R * K) ≤ (G.clone K).unsat σ' * (2 * (m * Fintype.card R * K)) := by
      rw [hstar]
      have h₁ : (G.clone K).unsat σ' * (Fintype.card E + m * Fintype.card R * K) ≤
          (G.clone K).unsat σ' * (2 * (m * Fintype.card R * K)) :=
        mul_le_mul_of_nonneg_left (by linarith) hu'
      refine le_trans ?_ h₁
      unfold unsat
      rw [hall, Nat.cast_add]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    nlinarith

/-- **Cloning keeps soundness**, with the constants of `clone_step`. -/
theorem Sound.clone {S : (Fin m → Bool) → Prop} {ε α e : ℝ} (h : G.Sound S ε α) (hε : 0 ≤ ε)
    (he : ε ≤ e) (hα : α ≤ 1)
    (hK : m * Fintype.card R * K = 0 ∨ Fintype.card E ≤ m * Fintype.card R * K)
    (hK' : m * Fintype.card R * K ≤ 2 * Fintype.card E) :
    (G.clone K).Sound S (1 / 3 * ε / (1 + 1 / 3 * e * 2)) (1 / 3 * α) :=
  h.of_step hε he (by norm_num) zero_le_two hα fun σ' =>
    ⟨σ' ∘ .inl, G.clone_step K hK hK' σ'⟩

/-- **Cloning keeps completeness.** -/
theorem Complete.clone {S : (Fin m → Bool) → Prop} (h : G.Complete S) :
    (G.clone K).Complete S := by
  refine h.of_step fun σ w h₁ h₂ => ?_
  refine ⟨Sum.elim σ fun c => σ (G.slot (c.1, c.2.1)), ?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro (e | c)
    · exact h₁ e
    · exact beq_self_eq_true (G.ext (c.1, c.2.1) (σ (G.slot (c.1, c.2.1))))
  · rw [dist_eq_zero_iff] at h₂ ⊢
    intro j
    exact h₂ (j.1, j.2.1)

end CGraph

end TrulyConcurrentDebate.PCPP
