module

public import TrulyConcurrentDebate.TabNext

/-!
# The honest assignments of the rounds

Completeness of a round (`CGraph.Complete.round`) gives, for an assignment that satisfies every
constraint and whose copies agree with an input, such an assignment of the next graph. The proof
builds it step by step: the clones take the values of their copies, the ends take the values of
their vertices, the vertices added by the expander take a fixed value, the powered vertices hold the
opinions of the assignment, and the composed graph holds the blocks, the long codes and the answers
to the tests, as in the proofs of completeness of the steps in Sections 3 and 4 of Dinur's paper.
Here that assignment is written out, as `NGraph.honestNext`, so that it can later be computed.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander

/- The values of the powered graphs need large instances. -/
set_option synthInstance.maxSize 4096

/-! ### The steps of a round -/

namespace CGraph

variable {V E A R : Type*} {m : ℕ}

/-- The honest assignment of the cloned graph: each clone takes the value of the vertex of its
copy. -/
def cloneHonest (G : CGraph V E A R m) (K : ℕ) (σ : V → A) : V ⊕ Fin m × R × Fin K → A :=
  Sum.elim σ fun c => σ (G.slot (c.1, c.2.1))

/-- **Cloning keeps an honest assignment honest.** -/
theorem honest_clone [Fintype E] [Fintype R] (G : CGraph V E A R m) (K : ℕ) {σ : V → A}
    {w : Fin m → Bool} (h₁ : G.unsat σ = 0) (h₂ : G.dist σ w = 0) :
    (G.clone K).unsat (G.cloneHonest K σ) = 0 ∧ (G.clone K).dist (G.cloneHonest K σ) w = 0 := by
  refine ⟨?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro (e | c)
    · exact h₁ e
    · exact beq_self_eq_true (G.ext (c.1, c.2.1) (σ (G.slot (c.1, c.2.1))))
  · rw [dist_eq_zero_iff] at h₂ ⊢
    intro j
    exact h₂ (j.1, j.2.1)

/-- **Degree reduction keeps an honest assignment honest**: each end takes the value of its
vertex. -/
theorem honest_reduce [Fintype E] [DecidableEq V] [DecidableEq A] [Fintype R]
    (G : CGraph V E A R m) (ι : G.Numbering) (s : Fin m × R → E × Bool)
    (hs : ∀ j, G.endpt (s j) = G.slot j) {σ : V → A} {w : Fin m → Bool} (h₁ : G.unsat σ = 0)
    (h₂ : G.dist σ w = 0) :
    (G.reduce ι s).toC.unsat (fun h => σ (G.endpt h)) = 0 ∧
      (G.reduce ι s).toC.dist (fun h => σ (G.endpt h)) w = 0 := by
  refine ⟨?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro ⟨⟨e, b⟩, _ | p⟩
    · cases b
      · exact h₁ e
      · change G.con e (σ (G.src e)) (σ (G.tgt e)) = true
        exact h₁ e
    · change (σ (G.endpt (e, b)) ==
        σ (G.endpt (cloudRot ι (G.endpt (e, b)) ⟨(e, b), rfl⟩ p).1.val)) = true
      rw [(cloudRot ι (G.endpt (e, b)) ⟨(e, b), rfl⟩ p).1.property]
      exact beq_self_eq_true _
  · rw [dist_eq_zero_iff] at h₂ ⊢
    intro j
    change G.ext j (σ (G.endpt (s j))) = w j.1
    rw [hs j]
    exact h₂ j

end CGraph

namespace RCGraph

variable {V L A R : Type*} {m : ℕ}

/-- **Expanderizing keeps an honest assignment honest**: the new vertices take the value `a₀`. -/
theorem honest_expanderize [Fintype V] [Fintype L] [Fintype R] (G : RCGraph V L A R m) {n : ℕ}
    (e : V ≃ Fin n) (a₀ : A) {σ : V → A} {w : Fin m → Bool} (h₁ : G.toC.unsat σ = 0)
    (h₂ : G.toC.dist σ w = 0) :
    ((G.pad (expPad e)).addVoid (Margulis.graph _)).toC.unsat
        (fun z => ((expPad e).inv z).elim a₀ σ) = 0 ∧
      ((G.pad (expPad e)).addVoid (Margulis.graph _)).toC.dist
        (fun z => ((expPad e).inv z).elim a₀ σ) w = 0 := by
  have hσ : (fun z => ((expPad e).inv z).elim a₀ σ) ∘ (expPad e).emb = σ := by
    funext v
    simp [(expPad e).inv_emb]
  refine ⟨?_, ?_⟩
  · have hp := G.unsat_pad (expPad e) fun z => ((expPad e).inv z).elim a₀ σ
    have hv := (G.pad (expPad e)).unsat_addVoid (Margulis.graph _)
      fun z => ((expPad e).inv z).elim a₀ σ
    rw [hσ, h₁, mul_zero] at hp
    have hW : (0 : ℝ) < Fintype.card (Margulis.Pt (Margulis.side n)) := by
      exact_mod_cast Fintype.card_pos
    have hp0 : (G.pad (expPad e)).toC.unsat (fun z => ((expPad e).inv z).elim a₀ σ) = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact absurd h hW.ne'
      · exact h
    rw [hp0, mul_zero] at hv
    have h8 : (0 : ℝ) < Fintype.card L + Fintype.card (Fin 8) := by
      simp only [Fintype.card_fin]
      positivity
    rcases mul_eq_zero.mp hv with h | h
    · exact absurd h h8.ne'
    · exact h
  · rw [RCGraph.dist_addVoid, RCGraph.dist_pad, hσ, h₂]

end RCGraph

namespace CGraph

variable {V E A R : Type*} {m b : ℕ} [Fintype A]

/-- **Composition keeps an honest assignment honest**: the composed graph holds the blocks of the
values, the long codes of the joined blocks and the true answers to the tests. -/
theorem honest_compose [Fintype E] [Fintype R] (P : CGraph V E A R m)
    (code : A → Fin b → ZMod 2) (lab : V → A → Bool)
    (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) {σ : V → A} {w : Fin m → Bool}
    (h₁ : P.unsat σ = 0) (h₂ : P.dist σ w = 0) :
    (P.compose code lab).unsat (P.honest code lab σ) = 0 ∧
      (P.compose code lab).dist (P.honest code lab σ) w = 0 := by
  refine ⟨?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro ⟨⟨e, τ⟩, i⟩
    have hz : P.edgePred code lab e (P.honestInput code lab σ e) = true := by
      simp only [edgePred, pred, decide_eq_true_eq]
      exact ⟨σ (P.src e), σ (P.tgt e), h₁ e, rfl⟩
    have hv := view_eq (P := P) (P.honest code lab σ) e (queries (P.edgePred code lab e) τ i)
    change (accept τ.1 (P.honest code lab σ (.inr (.inr (e, τ)))) &&
      (P.honest code lab σ (.inr (.inr (e, τ))) i ==
        P.honest code lab σ (P.qvert e (queries (P.edgePred code lab e) τ i)) 0)) = true
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨accept_code hz τ, hv⟩
  · rw [dist_eq_zero_iff] at h₂ ⊢
    rintro ⟨i, r, k⟩
    change blk code (lab (P.slot (i, r))) (σ (P.slot (i, r))) (Fin.natAdd (2 ^ b) k) = w i
    rw [blk, Fin.append_right, ← hlab]
    exact h₂ (i, r)

end CGraph

/-! ### A round -/

namespace NGraph

variable {m : ℕ} (H : NGraph m)

/-- The value of the vertices that the expander adds. -/
def padValue : Bits := fun _ => false

/-- The honest assignment of the expanderized graph of a round. -/
def xHonest (σ : Fin H.nV → Bits) (z : Margulis.Pt (Margulis.side H.nW)) : Bits :=
  ((RCGraph.expPad H.eW).inv z).elim padValue fun h =>
    H.graph.cloneHonest H.clones σ ((H.graph.clone H.clones).endpt h)

/-- The honest assignment of the powered graph of a round: the opinions of `xHonest`. -/
noncomputable def powHonest (σ : Fin H.nV → Bits) : Margulis.Pt (Margulis.side H.nW) → PowVal :=
  H.X.opinions (H.xHonest σ)

/-- **The honest assignment of the next graph.** -/
noncomputable def honestNext (σ : Fin H.nV → Bits) : Fin H.next.nV → Bits :=
  (H.X.power gapT gapΔ).honest roundCode CGraph.selfBit (H.powHonest σ) ∘ (vertEquiv _).symm

/-- **A round keeps an honest assignment honest.** -/
theorem honest_next (hH : H.Good) {σ : Fin H.nV → Bits} {w : Fin m → Bool}
    (h₁ : H.graph.unsat σ = 0) (h₂ : H.graph.dist σ w = 0) :
    H.next.graph.unsat (H.honestNext σ) = 0 ∧ H.next.graph.dist (H.honestNext σ) w = 0 := by
  obtain ⟨c₁, c₂⟩ := H.graph.honest_clone H.clones h₁ h₂
  obtain ⟨r₁, r₂⟩ := (H.graph.clone H.clones).honest_reduce H.ι (CGraph.cloneEnd _ H.clones)
    (fun _ => rfl) c₁ c₂
  obtain ⟨x₁, x₂⟩ := (CGraph.prep H.graph H.clones H.ι).honest_expanderize H.eW padValue r₁ r₂
  obtain ⟨p₁, p₂⟩ := H.X.power_complete (T := gapT) (Δ := gapΔ) (by unfold gapT; omega)
    (H.xHonest σ) x₁ w
  rw [show H.X.toC.dist (H.xHonest σ) w = 0 from x₂] at p₂
  obtain ⟨q₁, q₂⟩ := (H.X.power gapT gapΔ).honest_compose roundCode CGraph.selfBit
    (fun j a => hH.ext (j.1, j.2.1) (a (.of []))) p₁ p₂
  have hc : (fun v => H.honestNext σ (vertEquiv _ v)) =
      (H.X.power gapT gapΔ).honest roundCode CGraph.selfBit (H.powHonest σ) := by
    funext v
    exact congrArg ((H.X.power gapT gapΔ).honest roundCode CGraph.selfBit (H.powHonest σ))
      ((vertEquiv _).symm_apply_apply v)
  rw [next_graph]
  exact ⟨(CGraph.unsat_relabel H.C _ _ _ (H.honestNext σ)).trans
    ((congrArg H.C.unsat hc).trans q₁),
    (CGraph.dist_relabel H.C _ _ _ (H.honestNext σ) w).trans
      ((congrArg (fun τ => H.C.dist τ w) hc).trans q₂)⟩

/-- A graph with an assignment of its vertices. -/
abbrev Assigned (m : ℕ) := Σ H : NGraph m, (Fin H.nV → Bits)

/-- A round on a graph with its honest assignment. -/
noncomputable def honestStep (p : Assigned m) : Assigned m := ⟨p.1.next, p.1.honestNext p.2⟩

theorem honestStep_iterate_fst (p : Assigned m) (k : ℕ) :
    (honestStep^[k] p).1 = next^[k] p.1 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

/-- **The rounds keep an honest assignment honest.** -/
theorem honest_iterate {p : Assigned m} (hp : p.1.Good) {w : Fin m → Bool}
    (h₁ : p.1.graph.unsat p.2 = 0) (h₂ : p.1.graph.dist p.2 w = 0) (k : ℕ) :
    (honestStep^[k] p).1.Good ∧ (honestStep^[k] p).1.graph.unsat (honestStep^[k] p).2 = 0 ∧
      (honestStep^[k] p).1.graph.dist (honestStep^[k] p).2 w = 0 := by
  induction k generalizing p with
  | zero => exact ⟨hp, h₁, h₂⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h₁', h₂'⟩ := p.1.honest_next hp h₁ h₂
    exact ih (p := honestStep p) hp.next h₁' h₂'

end NGraph

end TrulyConcurrentDebate.PCPP
