module

public import TrulyConcurrentDebate.Amplification
public import TrulyConcurrentDebate.Circuit

/-!
# The first constraint graph, and the iteration

Dinur, proof of Corollary 4.2: "We reduce from constraint graph satisfiability." Her first graph
comes from 3SAT (Proposition 2.1): "Put a vertex for each clause". Here it comes from a circuit.
Each node has a vertex, which holds the value at the node and the values at its two inputs, and
each input bit has a vertex, which is the copy of that bit. The two edges at a node check the gate
and one input each. A loop at the output checks that the output is true, and a loop at each input
bit checks nothing. An assignment that satisfies every edge evaluates the circuit on the bits of
its copies, so an assignment whose copies are not a satisfying input violates at least one edge,
which is the bound `SAT(G0) ≥ 1/|E(G0)|` of Dinur's proof.

The iteration then runs, as in Dinur's proof, "k = log |E(G0)| = O(log n)" rounds. After them the
fraction of violated constraints is at least `ampε` times the distance of the copies from the
satisfying inputs, up to the cap `roundβ`, and the sizes are polynomial in the size of the circuit.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset

variable {m : ℕ}

/-! ### The graph of a circuit -/

namespace Initial

variable (C : Circuit m)

/-- The edges of the first graph: two at each node, the loop at the output (`none`) and a loop at
each input bit. -/
abbrev Edge := (Fin C.size × Bool) ⊕ Option (Fin m)

/-- The vertices: the nodes and the input bits. -/
abbrev Vert := Fin C.size ⊕ Fin m

/-- The node at the far end of an edge at a node: an input of a gate, the input bit of a literal,
or the node itself for a constant. -/
def far (v : Fin C.size) (s : Bool) : Vert C :=
  match C.node v with
  | .lit j _ => .inr j
  | .const _ => .inl v
  | .and a b => .inl ⟨((if s then b else a : Fin v) : ℕ), (if s then b else a).isLt.trans v.isLt⟩
  | .or a b => .inl ⟨((if s then b else a : Fin v) : ℕ), (if s then b else a).isLt.trans v.isLt⟩

/-- The constraint of an edge at a node. The vertex of a node holds its value in bit `0` and the
values of its inputs in bits `1` and `2`. -/
def check (v : Fin C.size) (s : Bool) (α β : Bits) : Bool :=
  match C.node v with
  | .lit _ b => α 0 == (β 0 == b)
  | .const b => α 0 == b
  | .and _ _ => (α 0 == (α 1 && α 2)) && ((if s then α 2 else α 1) == β 0)
  | .or _ _ => (α 0 == (α 1 || α 2)) && ((if s then α 2 else α 1) == β 0)

/-- **The first graph** of a circuit. Each input bit has one copy, its own vertex. -/
def graph : CGraph (Vert C) (Edge C) Bits (Fin 1) m where
  src e := match e with
    | .inl (v, _) => .inl v
    | .inr none => .inl C.output
    | .inr (some j) => .inr j
  tgt e := match e with
    | .inl (v, s) => far C v s
    | .inr none => .inl C.output
    | .inr (some j) => .inr j
  con e := match e with
    | .inl (v, s) => check C v s
    | .inr none => fun α _ => α 0
    | .inr (some _) => fun _ _ => true
  slot j := .inr j.1
  ext _ a := a 0

variable {C}

/-- An assignment that satisfies every edge evaluates the circuit on the bits of its copies. -/
theorem value_eq {σ : Vert C → Bits} (hall : ∀ e, (graph C).holds σ e = true) (v : Fin C.size) :
    σ (.inl v) 0 = C.evalAt (fun j => σ (.inr j) 0) v := by
  have h₀ := hall (.inl (v, false))
  have h₁ := hall (.inl (v, true))
  simp only [CGraph.holds, graph, far, check] at h₀ h₁
  rw [Circuit.evalAt]
  split
  · next j b heq =>
    simp only [heq, beq_iff_eq] at h₀
    exact h₀
  · next b heq =>
    simp only [heq, beq_iff_eq] at h₀
    exact h₀
  · next a b heq =>
    simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h₀ h₁
    rw [h₀.1, h₀.2, h₁.2, value_eq hall, value_eq hall]
  · next a b heq =>
    simp only [heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h₀ h₁
    rw [h₀.1, h₀.2, h₁.2, value_eq hall, value_eq hall]
termination_by v.val

theorem one_le_card_edge : 1 ≤ Fintype.card (Edge C) := Fintype.card_pos

/-- **Soundness of the first graph**: an assignment whose copies are at distance at least `μ > 0`
from every satisfying input violates at least one of the `|E|` edges. -/
theorem sound (α : ℝ) : (graph C).Sound (fun w => C.eval w = true)
    (1 / Fintype.card (Edge C)) α := by
  intro σ μ hμ hw
  have hE : (0 : ℝ) < Fintype.card (Edge C) := by exact_mod_cast one_le_card_edge
  rcases le_or_gt μ 0 with h0 | h0
  · exact (min_le_left _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h0).trans
      (CGraph.unsat_nonneg _ _))
  · by_cases hall : ∀ e, (graph C).holds σ e = true
    · exfalso
      have hy : C.eval (fun j => σ (.inr j) 0) = true := by
        have h := hall (.inr none)
        simp only [CGraph.holds, graph] at h
        rw [value_eq hall] at h
        exact h
      have hd : (graph C).dist σ (fun j => σ (.inr j) 0) = 0 :=
        prob_eq_zero fun j => by simp [graph]
      linarith [hw _ hy]
    · push Not at hall
      obtain ⟨e, he⟩ := hall
      have h₁ : 1 / (Fintype.card (Edge C) : ℝ) ≤ (graph C).unsat σ := by
        unfold CGraph.unsat prob
        have : 1 ≤ #{x | (!(graph C).holds σ x) = true} :=
          Finset.card_pos.mpr ⟨e, by simp [he]⟩
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) hE.le
      calc min (1 / (Fintype.card (Edge C) : ℝ) * μ) α
          ≤ 1 / (Fintype.card (Edge C) : ℝ) * μ := min_le_left _ _
        _ ≤ 1 / (Fintype.card (Edge C) : ℝ) := mul_le_of_le_one_right (by positivity) hμ
        _ ≤ _ := h₁

/-- The values at the two inputs of a gate. -/
def args (y : Fin m → Bool) (v : Fin C.size) : Bool × Bool :=
  match C.node v with
  | .and a b => (C.evalAt y ⟨a, a.isLt.trans v.isLt⟩, C.evalAt y ⟨b, b.isLt.trans v.isLt⟩)
  | .or a b => (C.evalAt y ⟨a, a.isLt.trans v.isLt⟩, C.evalAt y ⟨b, b.isLt.trans v.isLt⟩)
  | _ => (false, false)

/-- The assignment of an input: the values at each node and at its inputs, and the input bits. -/
def honest (y : Fin m → Bool) : Vert C → Bits
  | .inl v => fun i => if i = 1 then (args y v).1 else if i = 2 then (args y v).2 else
      C.evalAt y v
  | .inr j => fun _ => y j

theorem honest_zero (y : Fin m → Bool) (v : Fin C.size) : honest y (.inl v) 0 = C.evalAt y v :=
  rfl

theorem holds_honest (y : Fin m → Bool) (hy : C.eval y = true) (e : Edge C) :
    (graph C).holds (honest y) e = true := by
  rcases e with ⟨v, s⟩ | _ | j
  · simp only [CGraph.holds, graph, far, check]
    rw [honest_zero]
    split
    · next j b heq =>
      rw [Circuit.evalAt]
      simp [heq, honest]
    · next b heq =>
      rw [Circuit.evalAt]
      simp only [heq, beq_self_eq_true]
    · next a b heq =>
      rw [Circuit.evalAt]
      cases s <;> simp [heq, honest, args]
    · next a b heq =>
      rw [Circuit.evalAt]
      cases s <;> simp [heq, honest, args]
  · exact hy
  · rfl

/-- **Completeness of the first graph**. -/
theorem complete : (graph C).Complete fun w => C.eval w = true := by
  intro w hw
  refine ⟨honest w, prob_eq_zero fun e => by simp [holds_honest w hw e], prob_eq_zero fun j => ?_⟩
  simp [graph, honest]

end Initial

/-! ### The numbered first graph and the iteration -/

namespace NGraph

open Initial

variable (C : Circuit m)

/-- The edges of the first graph, numbered: two at each node, the loop at the output and the
loops at the input bits. -/
def edgeEquiv0 : Edge C ≃ Fin (C.size * 2 + (m + 1)) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)
    (finSuccEquiv m).symm).trans finSumFinEquiv

/-- **The first graph** of a circuit, numbered. -/
def initial : NGraph m where
  nV := C.size + m
  nE := C.size * 2 + (m + 1)
  nR := 1
  graph := (Initial.graph C).relabel finSumFinEquiv (edgeEquiv0 C) (Equiv.refl _)

theorem nE_initial : (initial C).nE = C.size * 2 + (m + 1) := rfl

theorem card_edge : Fintype.card (Edge C) = C.size * 2 + (m + 1) := by
  simp

theorem good_initial : (initial C).Good where
  ext _ _ := rfl
  copies := by
    change m * 1 ≤ C.size * 2 + (m + 1)
    omega
  copies_pos := Nat.one_pos

theorem sound_initial (α : ℝ) : (initial C).graph.Sound (fun w => C.eval w = true)
    (1 / (initial C).nE) α := by
  have h := (Initial.sound (C := C) α).relabel finSumFinEquiv (edgeEquiv0 C) (Equiv.refl _)
  rwa [card_edge] at h

theorem complete_initial : (initial C).graph.Complete fun w => C.eval w = true :=
  Initial.complete.relabel _ _ _

/-- The number of rounds, `k = log |E(G0)|`. -/
noncomputable def rounds : ℕ := Nat.clog 2 (initial C).nE

/-- **The amplified graph** of a circuit: the first graph after `k = log |E(G0)|` rounds. -/
noncomputable def amplified : NGraph m := next^[rounds C] (initial C)

theorem good_amplified : (amplified C).Good := good_iterate (good_initial C) _

theorem complete_amplified : (amplified C).graph.Complete fun w => C.eval w = true :=
  complete_iterate (good_initial C) (complete_initial C) _

theorem ampε_le_one : ampε ≤ 1 := by
  have hC := roundC_ge
  have hB : 1 ≤ roundB := by
    unfold roundB
    norm_num
  unfold ampε
  rw [div_le_one (by positivity)]
  nlinarith

/-- **Soundness of the amplified graph** (Dinur, proof of Corollary 4.2): after `k` rounds the
fraction `1/|E(G0)|` has doubled `k` times, which is past `ampε`. -/
theorem sound_amplified : (amplified C).graph.Sound (fun w => C.eval w = true) ampε roundβ := by
  have hE : (0 : ℝ) < (initial C).nE := by
    rw [nE_initial]
    positivity
  have hε : (0 : ℝ) ≤ 1 / (initial C).nE := by positivity
  have h := sound_iterate (good_initial C) hε (sound_initial C roundβ) (rounds C)
  refine h.mono (le_of_eq (min_eq_right ?_).symm) le_rfl ampε_pos.le
  have hk : ((initial C).nE : ℝ) ≤ 2 ^ rounds C := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  calc ampε ≤ 1 := ampε_le_one
    _ = (initial C).nE * (1 / (initial C).nE) := by field_simp
    _ ≤ 2 ^ rounds C * (1 / (initial C).nE) := mul_le_mul_of_nonneg_right hk hε

/-- **The size of the amplified graph** is polynomial in the size of the first graph: "the size
of Gi for i ≤ k = O(log n) is bounded by C^i · size(G0) = poly(n)". -/
theorem nE_amplified_le :
    (amplified C).nE + 1 ≤ (roundF + 1) ^ rounds C * ((initial C).nE + 1) :=
  nE_iterate_le (good_initial C) _

end NGraph

end TrulyConcurrentDebate.PCPP
