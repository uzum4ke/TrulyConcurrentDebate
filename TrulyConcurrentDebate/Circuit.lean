module

public import TrulyConcurrentDebate.Basic

/-!
# Circuits and formulas

Boolean circuits with binary AND and OR gates above literals and constants, as in Lemma 8.3.
`Circuit` is a directed acyclic graph, whose gates may be shared. `Formula` is a tree. Unfolding
a circuit into a tree keeps its depth and its value, which is all that Lemma 8.3 needs.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- A tree of binary AND and OR gates above literals and constants, on `N` bits. -/
inductive Formula (N : ℕ) where
  /-- The literal that is true when the bit at `j` equals `b`. -/
  | lit (j : Fin N) (b : Bool)
  | const (b : Bool)
  | and (φ ψ : Formula N)
  | or (φ ψ : Formula N)

namespace Formula

variable {N : ℕ}

/-- The value of a formula on a word. -/
def eval : Formula N → Word N → Bool
  | lit j b, z => z j == b
  | const b, _ => b
  | and φ ψ, z => φ.eval z && ψ.eval z
  | or φ ψ, z => φ.eval z || ψ.eval z

/-- The number of gates on a longest path. Literals and constants have depth zero. -/
def depth : Formula N → ℕ
  | lit _ _ => 0
  | const _ => 0
  | and φ ψ => max φ.depth ψ.depth + 1
  | or φ ψ => max φ.depth ψ.depth + 1

/-- The negation of a formula by De Morgan's laws. -/
def neg : Formula N → Formula N
  | lit j b => lit j !b
  | const b => const !b
  | and φ ψ => or φ.neg ψ.neg
  | or φ ψ => and φ.neg ψ.neg

@[simp] theorem depth_neg (φ : Formula N) : φ.neg.depth = φ.depth := by
  induction φ <;> simp_all [neg, depth]

@[simp] theorem eval_neg (φ : Formula N) (z : Word N) : φ.neg.eval z = !φ.eval z := by
  induction φ with
  | lit j b => simp only [neg, eval]; cases z j <;> cases b <;> rfl
  | const b => rfl
  | and φ ψ h₁ h₂ => simp [neg, eval, h₁, h₂]
  | or φ ψ h₁ h₂ => simp [neg, eval, h₁, h₂]

end Formula

/-- A node of a circuit. The inputs of a gate are among the `v` earlier nodes. -/
inductive Node (N v : ℕ) where
  | lit (j : Fin N) (b : Bool)
  | const (b : Bool)
  | and (a b : Fin v)
  | or (a b : Fin v)

/-- A Boolean circuit with binary AND and OR gates above literals and constants. A gate may feed
several others. -/
structure Circuit (N : ℕ) where
  /-- The number of nodes. -/
  size : ℕ
  /-- The nodes, in an order in which every gate comes after its inputs. -/
  node : ∀ v : Fin size, Node N v
  /-- The output node. -/
  output : Fin size

namespace Circuit

variable {N : ℕ} (C : Circuit N)

/-- The value at each node. -/
def evalAt (z : Word N) (v : Fin C.size) : Bool :=
  match C.node v with
  | .lit j b => z j == b
  | .const b => b
  | .and a b => evalAt z ⟨a, a.isLt.trans v.isLt⟩ && evalAt z ⟨b, b.isLt.trans v.isLt⟩
  | .or a b => evalAt z ⟨a, a.isLt.trans v.isLt⟩ || evalAt z ⟨b, b.isLt.trans v.isLt⟩
termination_by v.val

/-- The number of gates on a longest path from the inputs to each node. -/
def depthAt (v : Fin C.size) : ℕ :=
  match C.node v with
  | .lit _ _ => 0
  | .const _ => 0
  | .and a b => max (depthAt ⟨a, a.isLt.trans v.isLt⟩) (depthAt ⟨b, b.isLt.trans v.isLt⟩) + 1
  | .or a b => max (depthAt ⟨a, a.isLt.trans v.isLt⟩) (depthAt ⟨b, b.isLt.trans v.isLt⟩) + 1
termination_by v.val

/-- The function computed by the circuit. -/
def eval (z : Word N) : Bool := C.evalAt z C.output

/-- The depth of the circuit. -/
def depth : ℕ := C.depthAt C.output

/-- The circuit above each node, unfolded into a tree. -/
def unfoldAt (v : Fin C.size) : Formula N :=
  match C.node v with
  | .lit j b => .lit j b
  | .const b => .const b
  | .and a b => .and (unfoldAt ⟨a, a.isLt.trans v.isLt⟩) (unfoldAt ⟨b, b.isLt.trans v.isLt⟩)
  | .or a b => .or (unfoldAt ⟨a, a.isLt.trans v.isLt⟩) (unfoldAt ⟨b, b.isLt.trans v.isLt⟩)
termination_by v.val

/-- The circuit unfolded into a tree. -/
def unfold : Formula N := C.unfoldAt C.output

theorem eval_unfoldAt (z : Word N) (v : Fin C.size) : (C.unfoldAt v).eval z = C.evalAt z v := by
  rw [unfoldAt, evalAt]
  split <;> simp only [Formula.eval]
  · rw [eval_unfoldAt, eval_unfoldAt]
  · rw [eval_unfoldAt, eval_unfoldAt]
termination_by v.val

theorem depth_unfoldAt (v : Fin C.size) : (C.unfoldAt v).depth = C.depthAt v := by
  rw [unfoldAt, depthAt]
  split <;> simp only [Formula.depth]
  · rw [depth_unfoldAt, depth_unfoldAt]
  · rw [depth_unfoldAt, depth_unfoldAt]
termination_by v.val

@[simp] theorem eval_unfold (z : Word N) : C.unfold.eval z = C.eval z := C.eval_unfoldAt z _

@[simp] theorem depth_unfold : C.unfold.depth = C.depth := C.depth_unfoldAt _

end Circuit

end TrulyConcurrentDebate
