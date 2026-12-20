module

public import TrulyConcurrentDebate.RotationGraph

/-!
# Constraint graphs with copies of the input

Dinur, *The PCP theorem by gap amplification*, Definition 2.1: "`G = ⟨(V, E), Σ, C⟩` is called a
constraint graph, if (V, E) is an undirected graph", each vertex is a variable with values in `Σ`,
and "each edge e ∈ E, carries a constraint". Here the edges are a type `E` with two ends each.
The fraction of edges whose constraint an assignment `σ` violates is `unsat σ`, Dinur's
`UNSAT_σ(G)`. A regular constraint graph, `RCGraph`, is given by a rotation map instead, with the
same constraint read from either end of an edge; its edges are its directed edges.

For a proof of proximity the graph also carries copies of the bits of an input `w` of length `m`.
Each input bit has the same number of copies, indexed by `R`, and each copy is a vertex together
with a bit of its value. `dist σ w` is the fraction of copies at which `σ` disagrees with `w`.
`Sound S ε α` says that every assignment violates at least `min(εμ, α)` of the constraints if its
copies are at distance at least `μ` from every input in `S`. `Complete S` says that each input in
`S` has an assignment with consistent copies that satisfies every constraint.

`Sound.of_step` is the bookkeeping for one operation on graphs: if each assignment of the new graph
decodes to one of the old graph with a constant fraction of its violations, and the copies move by
at most a constant times the new violations, soundness passes to the new graph with constants
changed. The copies are the formalisation's own device; Dinur does not treat proximity.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Expander

/-- **A constraint graph** (Dinur, Definition 2.1) with copies of an input of `m` bits. -/
structure CGraph (V E A R : Type*) (m : ℕ) where
  /-- One end of an edge. -/
  src : E → V
  /-- The other end of an edge. -/
  tgt : E → V
  /-- The constraint on an edge, on the values at its two ends. -/
  con : E → A → A → Bool
  /-- The vertex of a copy. -/
  slot : Fin m × R → V
  /-- The bit of the value that a copy holds. -/
  ext : Fin m × R → A → Bool

namespace CGraph

variable {V E A R : Type*} {m : ℕ} (G : CGraph V E A R m)

/-- Whether an assignment satisfies the constraint on an edge. -/
def holds (σ : V → A) (e : E) : Bool := G.con e (σ (G.src e)) (σ (G.tgt e))

section Measures

variable [Fintype E] [Fintype R]

/-- The fraction of edges whose constraint `σ` violates, Dinur's `UNSAT_σ(G)`. -/
noncomputable def unsat (σ : V → A) : ℝ := prob fun e : E => !G.holds σ e

/-- The fraction of copies at which `σ` disagrees with the input `w`. -/
noncomputable def dist (σ : V → A) (w : Fin m → Bool) : ℝ :=
  prob fun j : Fin m × R => G.ext j (σ (G.slot j)) != w j.1

omit [Fintype R] in
theorem unsat_nonneg (σ : V → A) : 0 ≤ G.unsat σ := prob_nonneg _

omit [Fintype R] in
theorem unsat_le_one (σ : V → A) : G.unsat σ ≤ 1 := prob_le_one _

omit [Fintype E] in
theorem dist_nonneg (σ : V → A) (w : Fin m → Bool) : 0 ≤ G.dist σ w := prob_nonneg _

omit [Fintype E] in
theorem dist_le_one (σ : V → A) (w : Fin m → Bool) : G.dist σ w ≤ 1 := prob_le_one _

/-- **Soundness with proximity**: an assignment whose copies are at distance at least `μ` from
every input in `S` violates at least `min(εμ, α)` of the constraints. -/
def Sound (S : (Fin m → Bool) → Prop) (ε α : ℝ) : Prop :=
  ∀ (σ : V → A) (μ : ℝ), μ ≤ 1 → (∀ w, S w → μ ≤ G.dist σ w) → min (ε * μ) α ≤ G.unsat σ

/-- **Completeness**: each input in `S` has an assignment that satisfies every constraint and whose
copies agree with the input. -/
def Complete (S : (Fin m → Bool) → Prop) : Prop :=
  ∀ w, S w → ∃ σ : V → A, G.unsat σ = 0 ∧ G.dist σ w = 0

variable {G} in
theorem Sound.mono {S : (Fin m → Bool) → Prop} {ε α ε' α' : ℝ} (h : G.Sound S ε α)
    (hε : ε' ≤ ε) (hα : α' ≤ α) (hε' : 0 ≤ ε') : G.Sound S ε' α' := by
  intro σ μ hμ hw
  rcases le_or_gt 0 μ with h0 | h0
  · exact (min_le_min (mul_le_mul_of_nonneg_right hε h0) hα).trans (h σ μ hμ hw)
  · exact (min_le_left _ _).trans ((mul_nonpos_of_nonneg_of_nonpos hε' h0.le).trans
      (G.unsat_nonneg σ))

variable {G} in
/-- **One operation on constraint graphs.** Each assignment of the new graph `G'` decodes to an
assignment of `G`; the new graph violates at least `c` times the old violations, capped at `β`,
and the copies of the new assignment are at most `b` times the new violations farther from any
input than those of the decoded one. -/
theorem Sound.of_step {V' E' A' R' : Type*} [Fintype E'] [Fintype R']
    {G' : CGraph V' E' A' R' m} {S : (Fin m → Bool) → Prop} {ε α c b β e : ℝ}
    (h : G.Sound S ε α) (hε : 0 ≤ ε) (he : ε ≤ e) (hc : 0 < c) (hb : 0 ≤ b) (hαβ : α ≤ β)
    (hstep : ∀ σ' : V' → A', ∃ σ : V → A, c * min (G.unsat σ) β ≤ G'.unsat σ' ∧
      ∀ w, G'.dist σ' w ≤ G.dist σ w + b * G'.unsat σ') :
    G'.Sound S (c * ε / (1 + c * e * b)) (c * α) := by
  intro σ' μ' hμ' hw'
  obtain ⟨σ, h₁, h₂⟩ := hstep σ'
  set u' := G'.unsat σ' with hu'
  have hu'₀ : 0 ≤ u' := G'.unsat_nonneg σ'
  have hD : ∀ w, S w → μ' - b * u' ≤ G.dist σ w := fun w hw => by
    linarith [hw' w hw, h₂ w]
  have hmin := h σ (μ' - b * u') (by nlinarith) hD
  have hcu : c * min (ε * (μ' - b * u')) α ≤ u' := by
    refine le_trans ?_ h₁
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact le_min hmin ((min_le_right _ _).trans hαβ)
  have hpos : 0 < 1 + c * e * b := by
    have : 0 ≤ c * e * b := mul_nonneg (mul_nonneg hc.le (hε.trans he)) hb
    linarith
  rcases le_total (ε * (μ' - b * u')) α with hle | hle
  · rw [min_eq_left hle] at hcu
    refine (min_le_left _ _).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have : c * ε * b * u' ≤ c * e * b * u' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hc.le) hb) hu'₀
    nlinarith
  · rw [min_eq_right hle] at hcu
    exact (min_le_right _ _).trans hcu

variable {G} in
/-- Completeness passes to the new graph if each satisfying assignment with consistent copies has
a counterpart in the new graph. -/
theorem Complete.of_step {V' E' A' R' : Type*} [Fintype E'] [Fintype R']
    {G' : CGraph V' E' A' R' m} {S : (Fin m → Bool) → Prop} (h : G.Complete S)
    (hstep : ∀ σ : V → A, ∀ w, G.unsat σ = 0 → G.dist σ w = 0 →
      ∃ σ' : V' → A', G'.unsat σ' = 0 ∧ G'.dist σ' w = 0) : G'.Complete S := by
  intro w hw
  obtain ⟨σ, h₁, h₂⟩ := h w hw
  exact hstep σ w h₁ h₂

end Measures

theorem unsat_eq_zero_iff [Fintype E] {σ : V → A} :
    G.unsat σ = 0 ↔ ∀ e, G.holds σ e = true := by
  unfold unsat prob
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h) e
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at h
      simpa using h (mem_univ e)
    · have : IsEmpty E := by
        rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h
        exact h
      exact isEmptyElim e
  · intro h
    left
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    simp [h]

theorem dist_eq_zero_iff [Fintype R] {σ : V → A} {w : Fin m → Bool} :
    G.dist σ w = 0 ↔ ∀ j, G.ext j (σ (G.slot j)) = w j.1 := by
  unfold dist prob
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h) j
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at h
      simpa using h (mem_univ j)
    · have : IsEmpty (Fin m × R) := by
        rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h
        exact h
      exact isEmptyElim j
  · intro h
    left
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    simp [h]

/-! ### Ends of edges and leaves -/

/-- The ends of the edges: `(e, false)` is the first end of `e` and `(e, true)` the second. -/
def endpt (h : E × Bool) : V := bif h.2 then G.tgt h.1 else G.src h.1

/-- Every copy sits at a leaf: a vertex at exactly one end of one edge. -/
def Leaves [Fintype E] [DecidableEq V] : Prop :=
  ∀ j, #{h : E × Bool | G.endpt h = G.slot j} = 1

/-! ### Renaming the vertices, the edges and the copies -/

section Relabel

variable {V' E' R' : Type*}

/-- The same graph with its vertices, edges and copies renamed. -/
def relabel (eV : V ≃ V') (eE : E ≃ E') (eR : R ≃ R') : CGraph V' E' A R' m where
  src e := eV (G.src (eE.symm e))
  tgt e := eV (G.tgt (eE.symm e))
  con e := G.con (eE.symm e)
  slot j := eV (G.slot (j.1, eR.symm j.2))
  ext j := G.ext (j.1, eR.symm j.2)

variable [Fintype E] [Fintype R] [Fintype E'] [Fintype R']

omit [Fintype R] [Fintype R'] in
theorem unsat_relabel (eV : V ≃ V') (eE : E ≃ E') (eR : R ≃ R') (σ : V' → A) :
    (G.relabel eV eE eR).unsat σ = G.unsat (σ ∘ eV) := by
  unfold unsat
  rw [← prob_comp_equiv eE]
  refine prob_congr fun e => ?_
  simp [holds, relabel]

omit [Fintype E] [Fintype E'] in
theorem dist_relabel (eV : V ≃ V') (eE : E ≃ E') (eR : R ≃ R') (σ : V' → A)
    (w : Fin m → Bool) : (G.relabel eV eE eR).dist σ w = G.dist (σ ∘ eV) w := by
  unfold dist
  rw [← prob_comp_equiv ((Equiv.refl (Fin m)).prodCongr eR)]
  refine prob_congr fun j => ?_
  simp [relabel]

variable {G} in
theorem Sound.relabel {S : (Fin m → Bool) → Prop} {ε α : ℝ} (h : G.Sound S ε α) (eV : V ≃ V')
    (eE : E ≃ E') (eR : R ≃ R') : (G.relabel eV eE eR).Sound S ε α := by
  intro σ μ hμ hw
  rw [unsat_relabel]
  exact h _ μ hμ fun w hS => by simpa [dist_relabel] using hw w hS

variable {G} in
theorem Complete.relabel {S : (Fin m → Bool) → Prop} (h : G.Complete S) (eV : V ≃ V')
    (eE : E ≃ E') (eR : R ≃ R') : (G.relabel eV eE eR).Complete S := by
  intro w hw
  obtain ⟨σ, h₁, h₂⟩ := h w hw
  refine ⟨σ ∘ eV.symm, ?_, ?_⟩
  · rw [unsat_relabel]
    simpa [Function.comp_def] using h₁
  · rw [dist_relabel]
    simpa [Function.comp_def] using h₂

end Relabel

end CGraph

/-! ### Regular constraint graphs -/

/-- **A regular constraint graph**: a rotation map whose directed edges carry constraints, with the
same constraint read from either end, and copies of an input of `m` bits. -/
structure RCGraph (V L A R : Type*) (m : ℕ) extends RGraph V L where
  /-- The constraint on a directed edge, on the values at its tail and its head. -/
  con : V × L → A → A → Bool
  con_rot : ∀ e a b, con (rot e) b a = con e a b
  /-- The vertex of a copy. -/
  slot : Fin m × R → V
  /-- The bit of the value that a copy holds. -/
  ext : Fin m × R → A → Bool

namespace RCGraph

variable {V L A R : Type*} {m : ℕ} (G : RCGraph V L A R m)

/-- The constraint graph whose edges are the directed edges. -/
def toC : CGraph V (V × L) A R m where
  src e := e.1
  tgt e := G.head e
  con := G.con
  slot := G.slot
  ext := G.ext

theorem holds_rot (σ : V → A) (e : V × L) : G.toC.holds σ (G.rot e) = G.toC.holds σ e := by
  simp only [CGraph.holds, toC, RGraph.head, G.rot_rot, G.con_rot]

end RCGraph

end TrulyConcurrentDebate.PCPP
