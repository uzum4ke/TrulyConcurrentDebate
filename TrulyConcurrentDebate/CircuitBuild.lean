module

public import TrulyConcurrentDebate.Circuit

/-!
# Circuits from lists of entries

A circuit is written as a list of entries, one for each node: a literal, a constant, or an AND or
OR gate with the addresses of its two inputs. `Circuit.ofFn` builds the circuit with the entry
`e v` at each address `v`. An entry that does not make sense at its address, a gate with an input
that does not come earlier or a literal of a bit that the input does not have, becomes the constant
false. `val` is the value at an address; the four lemmas `val_const`, `val_lit`, `val_and` and
`val_or` say that it follows the entries.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The entry of a node: a literal `(j, b)`, a constant, or a gate, AND for `true` and OR for
`false`, with the addresses of its inputs. -/
abbrev Entry := (ℕ × Bool) ⊕ (Bool ⊕ (Bool × (ℕ × ℕ)))

namespace Circuit

/-- The node of an entry at address `v`. An entry that does not make sense there becomes the
constant false. -/
def nodeOf (N v : ℕ) : Entry → Node N v
  | .inl (j, b) => if h : j < N then .lit ⟨j, h⟩ b else .const false
  | .inr (.inl b) => .const b
  | .inr (.inr (g, (a, b))) => if h : a < v ∧ b < v then
      (if g then .and ⟨a, h.1⟩ ⟨b, h.2⟩ else .or ⟨a, h.1⟩ ⟨b, h.2⟩) else .const false

/-- The circuit with the entry `e v` at each address `v < size`. -/
def ofFn (N size : ℕ) (e : ℕ → Entry) (out : Fin size) : Circuit N where
  size := size
  node v := nodeOf N v (e v)
  output := out

variable {N : ℕ}

/-- The value at an address, and false beyond the circuit. -/
def val (C : Circuit N) (z : Word N) (v : ℕ) : Bool :=
  if h : v < C.size then C.evalAt z ⟨v, h⟩ else false

theorem eval_eq_val (C : Circuit N) (z : Word N) : C.eval z = C.val z C.output := by
  simp [val, eval]

variable {size : ℕ} {e : ℕ → Entry} {out : Fin size} (z : Word N) {v : ℕ}

theorem val_const (hv : v < size) {b : Bool} (h : e v = .inr (.inl b)) :
    (ofFn N size e out).val z v = b := by
  have hv' : v < (ofFn N size e out).size := hv
  simp only [val, hv', ↓reduceDIte]
  rw [evalAt]
  simp [ofFn, h, nodeOf]

theorem val_lit (hv : v < size) {j : ℕ} {b : Bool} (h : e v = .inl (j, b)) (hj : j < N) :
    (ofFn N size e out).val z v = (z ⟨j, hj⟩ == b) := by
  have hv' : v < (ofFn N size e out).size := hv
  simp only [val, hv', ↓reduceDIte]
  rw [evalAt]
  simp [ofFn, h, nodeOf, hj]

theorem val_and (hv : v < size) {a b : ℕ} (h : e v = .inr (.inr (true, (a, b)))) (ha : a < v)
    (hb : b < v) :
    (ofFn N size e out).val z v = ((ofFn N size e out).val z a && (ofFn N size e out).val z b) := by
  have hv' : v < (ofFn N size e out).size := hv
  simp only [val, hv', ↓reduceDIte]
  rw [evalAt]
  simp [ofFn, h, nodeOf, ha, hb, ha.trans hv, hb.trans hv]

theorem val_or (hv : v < size) {a b : ℕ} (h : e v = .inr (.inr (false, (a, b)))) (ha : a < v)
    (hb : b < v) :
    (ofFn N size e out).val z v = ((ofFn N size e out).val z a || (ofFn N size e out).val z b) := by
  have hv' : v < (ofFn N size e out).size := hv
  simp only [val, hv', ↓reduceDIte]
  rw [evalAt]
  simp [ofFn, h, nodeOf, ha, hb, ha.trans hv, hb.trans hv]

end Circuit

end TrulyConcurrentDebate
