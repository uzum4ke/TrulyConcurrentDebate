module

public import TrulyConcurrentDebate.Tableau
public import TrulyConcurrentDebate.CircuitBuild
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import TrulyConcurrentDebate.CitedPCPP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The theorem of Cook and Levin

Dinur's proof of Corollary 4.2 starts from a problem about constraint graphs: "We reduce from
constraint graph satisfiability." The relations of the paper are decided by programs of the machine
model, and the reduction from them is the theorem of Cook and Levin: the run of a program for `T`
steps, on an input whose bits are constants or the bits of a word `y`, is written out as a circuit
with input `y`.

A cell of the tableau (`Tableau.lean`) is of one of finitely many kinds. The circuit has a wire for
each row `t ≤ T`, each of the `L + 2T + 3` positions of a window around the input of length `L`, and
each kind, which is true when the cell there is of that kind. The wires of the first row are
constants or literals. Each later wire is an OR, over the kinds of the three cells above it, of
ANDs, as the local rule `Program.view_succ` says. Cells more than `t` cells away from the input stay
blank (`Program.view_far`), so the window is wide enough. The output is true when the last row has
the head on a `one` followed by a blank, which is when the program outputs `true`
(`Program.output_iff`).
-/

@[expose] public section

namespace TrulyConcurrentDebate.CookLevin

open Machine Machine.Program

/-! ### Arithmetic of the addresses -/

theorem div_mod_mul_add {G X r : ℕ} (hr : r < G) : (X * G + r) / G = X ∧ (X * G + r) % G = r := by
  have hG : 0 < G := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hG, Nat.div_eq_of_lt hr, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem mul_add_lt {G X r N : ℕ} (hX : X < N) (hr : r < G) : X * G + r < N * G := by
  have : (X + 1) * G ≤ N * G := Nat.mul_le_mul_right _ hX
  rw [add_mul, one_mul] at this
  omega

theorem decode_triple {κ a b c : ℕ} (hb : b < κ) (hc : c < κ) :
    (a * (κ * κ) + b * κ + c) / (κ * κ) = a ∧ (a * (κ * κ) + b * κ + c) / κ % κ = b ∧
      (a * (κ * κ) + b * κ + c) % κ = c := by
  have e : a * (κ * κ) + b * κ + c = (a * κ + b) * κ + c := by ring
  obtain ⟨d₁, m₁⟩ := div_mod_mul_add (X := a * κ + b) hc
  obtain ⟨d₂, m₂⟩ := div_mod_mul_add (X := a) hb
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, e, d₁, d₂]
  · rw [e, d₁, m₂]
  · rw [e, m₁]

theorem encode_triple (κ τ : ℕ) : τ / (κ * κ) * (κ * κ) + τ / κ % κ * κ + τ % κ = τ := by
  have h₁ := Nat.div_add_mod τ κ
  have h₂ := Nat.div_add_mod (τ / κ) κ
  rw [← Nat.div_div_eq_div_mul]
  calc τ / κ / κ * (κ * κ) + τ / κ % κ * κ + τ % κ
      = (κ * (τ / κ / κ) + τ / κ % κ) * κ + τ % κ := by ring
    _ = τ := by rw [h₂, mul_comm, h₁]

theorem div_lt_of_lt_cube {κ τ : ℕ} (h : τ < κ ^ 3) : τ / (κ * κ) < κ := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp at h
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc τ < κ ^ 3 := h
      _ = κ * (κ * κ) := by ring

/-- One of a list of values is true, and the others are false. -/
theorem any_range_eq {n : ℕ} {f : ℕ → Bool} {τ : ℕ} (hτ : τ < n)
    (hf : ∀ τ' < n, τ' ≠ τ → f τ' = false) : (List.range n).any f = f τ := by
  cases h : f τ
  · rw [List.any_eq_false]
    intro τ' hτ'
    rw [List.mem_range] at hτ'
    by_cases e : τ' = τ
    · subst e
      simp [h]
    · simp [hf τ' hτ' e]
  · exact List.any_eq_true.mpr ⟨τ, List.mem_range.mpr hτ, h⟩

theorem any_range_succ (n : ℕ) (f : ℕ → Bool) :
    (List.range (n + 1)).any f = ((List.range n).any f || f n) := by
  rw [List.range_succ, List.any_append]
  simp

variable (p : Machine.Program)

/-! ### The kinds of cells -/

/-- The number of kinds of cells. -/
noncomputable def ncell : ℕ := Fintype.card p.Cell

/-- The number of a kind of cell. -/
noncomputable def idx (c : p.Cell) : ℕ := (Fintype.equivFin p.Cell c).val

/-- The kind of cell with a number. -/
noncomputable def cellOf (k : ℕ) : p.Cell :=
  if h : k < ncell p then (Fintype.equivFin p.Cell).symm ⟨k, h⟩ else (.blank, none)

theorem idx_lt (c : p.Cell) : idx p c < ncell p := (Fintype.equivFin p.Cell c).isLt

theorem ncell_pos : 0 < ncell p := Fintype.card_pos

theorem cellOf_idx (c : p.Cell) : cellOf p (idx p c) = c := by
  have h : idx p c < ncell p := idx_lt p c
  simp only [cellOf, h, ↓reduceDIte]
  simp [idx]

theorem idx_cellOf {k : ℕ} (hk : k < ncell p) : idx p (cellOf p k) = k := by
  simp [cellOf, hk, idx]

theorem cellOf_eq_iff {k : ℕ} (hk : k < ncell p) (c : p.Cell) :
    cellOf p k = c ↔ idx p c = k := by
  constructor
  · rintro rfl
    exact idx_cellOf p hk
  · rintro rfl
    exact cellOf_idx p c

theorem idx_injective : Function.Injective (idx p) := fun c c' h => by
  rw [← cellOf_idx p c, h, cellOf_idx]

/-! ### The layout of the circuit -/

variable (pat : List (Bool ⊕ ℕ)) (T : ℕ)

/-- The number of positions of a row: the input and `T + 1` positions on each side. -/
def width : ℕ := pat.length + 2 * T + 3

/-- The number of nodes for each wire after the first row: three for each kind of the three cells
above it. -/
noncomputable def gsize : ℕ := 3 * ncell p ^ 3

/-- The address of node `r` for the wire of kind `k` at position `i` of row `t`. Nodes `0` and `1`
are the constants. -/
noncomputable def addr (t i k r : ℕ) : ℕ :=
  2 + ((t * width pat T + i) * ncell p + k) * gsize p + r

/-- The wire of kind `k` at position `i` of row `t`: the last node of its block. -/
noncomputable def wire (t i k : ℕ) : ℕ := addr p pat T t i k (gsize p - 1)

/-- The wire of kind `k` to the left. Outside the window it is the constant for a blank cell
without the head. -/
noncomputable def left (t i k : ℕ) : ℕ :=
  if i = 0 then (if cellOf p k = (.blank, none) then 1 else 0) else wire p pat T t (i - 1) k

/-- The wire of kind `k` to the right. -/
noncomputable def right (t i k : ℕ) : ℕ :=
  if i + 1 = width pat T then (if cellOf p k = (.blank, none) then 1 else 0)
  else wire p pat T t (i + 1) k

/-- The address after the rows. -/
noncomputable def base2 : ℕ := 2 + (T + 1) * width pat T * ncell p * gsize p

/-- The number of states. -/
def nstates : ℕ := p.extraStates + 1

/-- The number of nodes: the rows, and `nstates + 2` nodes for each position of the output. -/
noncomputable def size : ℕ := base2 p pat T + width pat T * (nstates p + 2)

/-- The address of node `r` of the output at position `i`. -/
noncomputable def fin2 (i r : ℕ) : ℕ := base2 p pat T + (i * (nstates p + 2) + r)

/-! ### The entries -/

/-- A constant. -/
def cst (b : Bool) : Entry := .inr (.inl b)

/-- A literal. -/
def lit (j : ℕ) (b : Bool) : Entry := .inl (j, b)

/-- A gate: AND for `true`, OR for `false`. -/
def gate (g : Bool) (a b : ℕ) : Entry := .inr (.inr (g, (a, b)))

/-- The head in the first row: at position `0` of the tape, which is position `T + 1` of the
window. -/
def head0 (i : ℕ) : Option p.State := if i = T + 1 then some 0 else none

/-- The input at a position of the window: a constant bit, a bit of the word, or nothing. -/
def inputAt (i : ℕ) : Option (Bool ⊕ ℕ) := if T + 1 ≤ i then pat[i - (T + 1)]? else none

/-- The wire of kind `k` in the first row: a constant or a literal. -/
noncomputable def initEntry (i k : ℕ) : Entry :=
  match inputAt pat T i with
  | none => cst (decide (cellOf p k = (.blank, head0 p T i)))
  | some (.inl b) => cst (decide (cellOf p k = (Symbol.ofBool b, head0 p T i)))
  | some (.inr j) =>
    if (cellOf p k).2 = head0 p T i then
      match (cellOf p k).1 with
      | .one => lit j true
      | .zero => lit j false
      | .blank => cst false
    else cst false

/-- The kinds of the three cells above, from a number below `ncell ^ 3`. -/
noncomputable def k₁ (τ : ℕ) : ℕ := τ / (ncell p * ncell p)

noncomputable def k₂ (τ : ℕ) : ℕ := τ / ncell p % ncell p

noncomputable def k₃ (τ : ℕ) : ℕ := τ % ncell p

/-- The kind that the local rule gives for the three kinds of `τ`. -/
noncomputable def ruleIdx (τ : ℕ) : ℕ :=
  idx p (p.rule (cellOf p (k₁ p τ)) (cellOf p (k₂ p τ)) (cellOf p (k₃ p τ)))

/-- Node `r` of the wire of kind `k` at position `i` of row `t + 1`, at address `v`. For each `τ`
there are three nodes: the AND of the left and middle wires, the AND with the right wire, and the
OR with the earlier ones if the rule gives `k`. -/
noncomputable def gadget (t i k r v : ℕ) : Entry :=
  if r % 3 = 0 then gate true (left p pat T t i (k₁ p (r / 3))) (wire p pat T t i (k₂ p (r / 3)))
  else if r % 3 = 1 then gate true (v - 1) (right p pat T t i (k₃ p (r / 3)))
  else gate false (if r / 3 = 0 then 0 else v - 3) (if ruleIdx p (r / 3) = k then v - 1 else 0)

/-- The entry of node `r` of a block. -/
noncomputable def blockEntry (t i k r v : ℕ) : Entry :=
  if t = 0 then (if r + 1 = gsize p then initEntry p pat T i k else cst false)
  else gadget p pat T (t - 1) i k r v

/-- Node `r` of the output at position `i`: the OR over the states of the wires of a `one` with the
head, the AND with the wire of a blank to the right, and the OR with the earlier positions. -/
noncomputable def finalEntry (i r v : ℕ) : Entry :=
  if h : r < nstates p then
    gate false (if r = 0 then 0 else v - 1) (wire p pat T T i (idx p (.one, some ⟨r, h⟩)))
  else if r = nstates p then gate true (v - 1) (right p pat T T i (idx p (.blank, none)))
  else gate false (if i = 0 then 0 else v - (nstates p + 2)) (v - 1)

/-- The entry at each address. -/
noncomputable def entry (v : ℕ) : Entry :=
  if v = 0 then cst false
  else if v = 1 then cst true
  else if v < base2 p pat T then
    blockEntry p pat T ((v - 2) / gsize p / ncell p / width pat T)
      ((v - 2) / gsize p / ncell p % width pat T) ((v - 2) / gsize p % ncell p)
      ((v - 2) % gsize p) v
  else finalEntry p pat T ((v - base2 p pat T) / (nstates p + 2))
      ((v - base2 p pat T) % (nstates p + 2)) v

theorem two_le_base2 : 2 ≤ base2 p pat T := by
  unfold base2
  omega

theorem size_pos : 0 < size p pat T := by
  have := two_le_base2 p pat T
  unfold size
  omega

/-- **The tableau circuit** on `N` input bits. -/
noncomputable def circuit (N : ℕ) : Circuit N :=
  Circuit.ofFn N (size p pat T) (entry p pat T) ⟨size p pat T - 1, by
    have := size_pos p pat T
    omega⟩

/-- The input word: the constant bits of the pattern and the bits of `y`. -/
def fill {N : ℕ} (y : Word N) : List Bool :=
  pat.map fun c => c.elim id fun j => if h : j < N then y ⟨j, h⟩ else false

/-! ### Facts about the addresses -/

theorem width_pos : 0 < width pat T := by
  unfold width
  omega

theorem gsize_pos : 0 < gsize p := by
  have := ncell_pos p
  unfold gsize
  positivity

theorem gsize_sub_one : gsize p - 1 = 3 * (ncell p ^ 3 - 1) + 2 := by
  have h := Nat.one_le_pow 3 _ (ncell_pos p)
  unfold gsize
  generalize ncell p ^ 3 = c at h ⊢
  omega

variable {p pat T}

theorem addr_lt_base2 {t i k r : ℕ} (ht : t ≤ T) (hi : i < width pat T) (hk : k < ncell p)
    (hr : r < gsize p) : addr p pat T t i k r < base2 p pat T := by
  unfold addr base2
  have h₁ : t * width pat T + i < (T + 1) * width pat T :=
    calc t * width pat T + i < t * width pat T + width pat T := by omega
      _ = (t + 1) * width pat T := by ring
      _ ≤ (T + 1) * width pat T := Nat.mul_le_mul_right _ (by omega)
  have h₂ := mul_add_lt (G := ncell p) h₁ hk
  have h₃ := mul_add_lt (G := gsize p) h₂ hr
  omega

theorem addr_lt_addr {t i k r i' k' r' : ℕ} (hi' : i' < width pat T) (hk' : k' < ncell p)
    (hr' : r' < gsize p) : addr p pat T t i' k' r' < addr p pat T (t + 1) i k r := by
  unfold addr
  have h₁ : t * width pat T + i' < (t + 1) * width pat T := by
    calc t * width pat T + i' < t * width pat T + width pat T := by omega
      _ = (t + 1) * width pat T := by ring
  have h₂ := mul_add_lt (G := ncell p) h₁ hk'
  have h₃ := mul_add_lt (G := gsize p) h₂ hr'
  have h₄ : (t + 1) * width pat T * ncell p ≤ ((t + 1) * width pat T + i) * ncell p + k := by
    have := Nat.mul_le_mul_right (ncell p) (Nat.le_add_right ((t + 1) * width pat T) i)
    omega
  have h₅ := Nat.mul_le_mul_right (gsize p) h₄
  omega

theorem two_lt_addr_succ {t i k r : ℕ} : 2 < addr p pat T (t + 1) i k r := by
  have hw := width_pos pat T
  have hk := ncell_pos p
  have hg := gsize_pos p
  unfold addr
  have : 0 < ((t + 1) * width pat T + i) * ncell p + k := by positivity
  have : 0 < (((t + 1) * width pat T + i) * ncell p + k) * gsize p := by positivity
  omega

theorem entry_addr {t i k r : ℕ} (ht : t ≤ T) (hi : i < width pat T) (hk : k < ncell p)
    (hr : r < gsize p) : entry p pat T (addr p pat T t i k r) =
      blockEntry p pat T t i k r (addr p pat T t i k r) := by
  have hlt := addr_lt_base2 ht hi hk hr
  have h2 : 2 ≤ addr p pat T t i k r := by
    unfold addr
    omega
  have hsub : addr p pat T t i k r - 2 = ((t * width pat T + i) * ncell p + k) * gsize p + r := by
    unfold addr
    omega
  obtain ⟨d₁, m₁⟩ := div_mod_mul_add (X := (t * width pat T + i) * ncell p + k) hr
  obtain ⟨d₂, m₂⟩ := div_mod_mul_add (X := t * width pat T + i) hk
  obtain ⟨d₃, m₃⟩ := div_mod_mul_add (X := t) hi
  have e0 : addr p pat T t i k r ≠ 0 := by omega
  have e1 : addr p pat T t i k r ≠ 1 := by omega
  rw [entry]
  simp only [e0, e1, hlt, ↓reduceIte, hsub, d₁, m₁, d₂, m₂, d₃, m₃]

theorem entry_fin2 {i r : ℕ} (hr : r < nstates p + 2) :
    entry p pat T (fin2 p pat T i r) = finalEntry p pat T i r (fin2 p pat T i r) := by
  have h2 := two_le_base2 p pat T
  obtain ⟨d, m⟩ := div_mod_mul_add (X := i) hr
  have e0 : fin2 p pat T i r ≠ 0 := by
    unfold fin2
    omega
  have e1 : fin2 p pat T i r ≠ 1 := by
    unfold fin2
    omega
  have e2 : ¬ fin2 p pat T i r < base2 p pat T := by
    unfold fin2
    omega
  have hsub : fin2 p pat T i r - base2 p pat T = i * (nstates p + 2) + r := by
    unfold fin2
    omega
  rw [entry]
  simp only [e0, e1, e2, ↓reduceIte, hsub, d, m]

theorem addr_lt_size {t i k r : ℕ} (ht : t ≤ T) (hi : i < width pat T) (hk : k < ncell p)
    (hr : r < gsize p) : addr p pat T t i k r < size p pat T := by
  have := addr_lt_base2 ht hi hk hr
  unfold size
  omega

theorem fin2_lt_size {i r : ℕ} (hi : i < width pat T) (hr : r < nstates p + 2) :
    fin2 p pat T i r < size p pat T := by
  unfold fin2 size
  have := mul_add_lt (G := nstates p + 2) hi hr
  rw [mul_comm (width pat T)] at *
  omega

theorem decide_idx_eq {k : ℕ} (hk : k < ncell p) (c : p.Cell) :
    decide (idx p c = k) = decide (cellOf p k = c) :=
  decide_eq_decide.mpr (cellOf_eq_iff p hk c).symm

theorem decide_idx_idx (c c' : p.Cell) : decide (idx p c = idx p c') = decide (c = c') :=
  decide_eq_decide.mpr (idx_injective p).eq_iff

theorem wire_lt_addr {t i k r i' k' : ℕ} (hi' : i' < width pat T) (hk' : k' < ncell p) :
    wire p pat T t i' k' < addr p pat T (t + 1) i k r :=
  addr_lt_addr hi' hk' (by have := gsize_pos p; omega)

theorem left_lt_addr {t i k r k' : ℕ} (hi : i < width pat T) (hk' : k' < ncell p) :
    left p pat T t i k' < addr p pat T (t + 1) i k r := by
  have := two_lt_addr_succ (p := p) (pat := pat) (T := T) (t := t) (i := i) (k := k) (r := r)
  unfold left
  split
  · split <;> omega
  · exact wire_lt_addr (by omega) hk'

theorem right_lt_addr {t i k r k' : ℕ} (hi : i < width pat T) (hk' : k' < ncell p) :
    right p pat T t i k' < addr p pat T (t + 1) i k r := by
  have := two_lt_addr_succ (p := p) (pat := pat) (T := T) (t := t) (i := i) (k := k) (r := r)
  unfold right
  split
  · split <;> omega
  · exact wire_lt_addr (by omega) hk'

theorem wire_lt_base2 {i k : ℕ} (hi : i < width pat T) (hk : k < ncell p) :
    wire p pat T T i k < base2 p pat T :=
  addr_lt_base2 le_rfl hi hk (by have := gsize_pos p; omega)

theorem right_lt_base2 {i k : ℕ} (hi : i < width pat T) (hk : k < ncell p) :
    right p pat T T i k < base2 p pat T := by
  have := two_le_base2 p pat T
  unfold right
  split
  · split <;> omega
  · exact wire_lt_base2 (by omega) hk

theorem mem_of_inputAt {i : ℕ} {c : Bool ⊕ ℕ} (h : inputAt pat T i = some c) : c ∈ pat := by
  unfold inputAt at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

/-! ### The values of the wires -/

variable {N : ℕ} (y : Word N)

theorem val_cst {v : ℕ} (hv : v < size p pat T) {b : Bool} (h : entry p pat T v = cst b) :
    (circuit p pat T N).val y v = b :=
  Circuit.val_const y hv h

theorem val_lit {v : ℕ} (hv : v < size p pat T) {j : ℕ} {b : Bool}
    (h : entry p pat T v = lit j b) (hj : j < N) :
    (circuit p pat T N).val y v = (y ⟨j, hj⟩ == b) :=
  Circuit.val_lit y hv h hj

theorem val_gate {v a b : ℕ} (hv : v < size p pat T) {g : Bool}
    (h : entry p pat T v = gate g a b) (ha : a < v) (hb : b < v) :
    (circuit p pat T N).val y v = bif g then ((circuit p pat T N).val y a &&
      (circuit p pat T N).val y b) else ((circuit p pat T N).val y a ||
      (circuit p pat T N).val y b) := by
  cases g
  · exact Circuit.val_or y hv h ha hb
  · exact Circuit.val_and y hv h ha hb

theorem val_zero : (circuit p pat T N).val y 0 = false :=
  val_cst y (size_pos p pat T) (by simp [entry])

theorem val_one : (circuit p pat T N).val y 1 = true := by
  have := two_le_base2 p pat T
  exact val_cst y (by unfold size; omega) (by simp [entry])

theorem length_fill : (fill pat y).length = pat.length := by simp [fill]

theorem view_zero_window (i : ℕ) : p.view (fill pat y) 0 ((i : ℤ) - (T + 1)) =
    (((inputAt pat T i).map fun c => Symbol.ofBool (c.elim id fun j =>
      if h : j < N then y ⟨j, h⟩ else false)).getD .blank, head0 p T i) := by
  rw [view_zero]
  refine Prod.ext ?_ ?_
  · dsimp only
    rcases lt_or_ge i (T + 1) with hlt | hge
    · have e : ((i : ℤ) - (T + 1)) = Int.negSucc (T - i) := by
        rw [Int.negSucc_eq]
        omega
      rw [e, wordTape_nth_negSucc]
      simp [inputAt, show ¬ (T + 1 ≤ i) by omega]
    · have e : ((i : ℤ) - (T + 1)) = ((i - (T + 1) : ℕ) : ℤ) := by omega
      rw [e, wordTape_nth_nat]
      simp only [inputAt, hge, ↓reduceIte]
      rcases lt_or_ge (i - (T + 1)) pat.length with h | h
      · rw [List.getI_eq_getElem _ (by simpa [fill] using h), List.getElem?_eq_getElem h]
        simp [fill]
      · rw [List.getI_eq_default _ (by simpa [fill] using h), List.getElem?_eq_none h]
        rfl
  · dsimp only
    unfold head0
    by_cases h : i = T + 1
    · subst h
      simp
    · have : ((i : ℤ) - (T + 1)) ≠ 0 := by omega
      simp [h, this]

theorem val_wire_zero (hpat : ∀ j, Sum.inr j ∈ pat → j < N) {i k : ℕ} (hi : i < width pat T)
    (hk : k < ncell p) : (circuit p pat T N).val y (wire p pat T 0 i k) =
      decide (idx p (p.view (fill pat y) 0 ((i : ℤ) - (T + 1))) = k) := by
  have hg := gsize_pos p
  have hv : wire p pat T 0 i k < size p pat T := addr_lt_size (Nat.zero_le _) hi hk (by omega)
  have he : entry p pat T (wire p pat T 0 i k) = initEntry p pat T i k := by
    rw [wire, entry_addr (Nat.zero_le _) hi hk (by omega)]
    simp [blockEntry, show gsize p - 1 + 1 = gsize p by omega]
  rw [view_zero_window, decide_idx_eq hk]
  rcases hin : inputAt pat T i with _ | c
  · simp only [initEntry, hin] at he
    rw [val_cst y hv he]
    rfl
  · rcases c with b | j
    · simp only [initEntry, hin] at he
      rw [val_cst y hv he]
      rfl
    · have hj : j < N := hpat j (mem_of_inputAt hin)
      simp only [initEntry, hin] at he
      simp only [Option.map_some, Option.getD_some, Sum.elim_inr, hj, ↓reduceDIte]
      generalize cellOf p k = c at he ⊢
      obtain ⟨s, h'⟩ := c
      by_cases hh : h' = head0 p T i
      · subst hh
        simp only [↓reduceIte] at he
        cases s <;> dsimp only at he
        · rw [val_cst y hv he]
          cases y ⟨j, hj⟩ <;> simp [Symbol.ofBool]
        · rw [val_lit y hv he hj]
          cases y ⟨j, hj⟩ <;> simp [Symbol.ofBool]
        · rw [val_lit y hv he hj]
          cases y ⟨j, hj⟩ <;> simp [Symbol.ofBool]
      · simp only [hh, ↓reduceIte] at he
        rw [val_cst y hv he]
        simp [hh]

theorem val_left {t : ℕ} (IH : ∀ i < width pat T, ∀ k < ncell p,
    (circuit p pat T N).val y (wire p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1))) = k)) (ht : t ≤ T)
    {i k : ℕ} (hi : i < width pat T) (hk : k < ncell p) :
    (circuit p pat T N).val y (left p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1) - 1)) = k) := by
  unfold left
  split
  · next h0 =>
    subst h0
    have hfar : p.view (fill pat y) t (((0 : ℕ) : ℤ) - (T + 1) - 1) = (.blank, none) :=
      p.view_far _ t _ (Or.inl (by push_cast; omega))
    rw [hfar, decide_idx_eq hk]
    by_cases hc : cellOf p k = (.blank, none) <;> simp [hc, val_one, val_zero]
  · next h0 =>
    have e : (((i - 1 : ℕ) : ℤ) - (T + 1)) = (i : ℤ) - (T + 1) - 1 := by omega
    rw [IH (i - 1) (by omega) k hk, e]

theorem val_right {t : ℕ} (IH : ∀ i < width pat T, ∀ k < ncell p,
    (circuit p pat T N).val y (wire p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1))) = k)) (ht : t ≤ T)
    {i k : ℕ} (hi : i < width pat T) (hk : k < ncell p) :
    (circuit p pat T N).val y (right p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1) + 1)) = k) := by
  unfold right
  split
  · next h0 =>
    have hfar : p.view (fill pat y) t ((i : ℤ) - (T + 1) + 1) = (.blank, none) := by
      refine p.view_far _ t _ (Or.inr ?_)
      rw [length_fill]
      unfold width at h0
      omega
    rw [hfar, decide_idx_eq hk]
    by_cases hc : cellOf p k = (.blank, none) <;> simp [hc, val_one, val_zero]
  · next h0 =>
    have e : (((i + 1 : ℕ) : ℤ) - (T + 1)) = (i : ℤ) - (T + 1) + 1 := by omega
    rw [IH (i + 1) (by omega) k hk, e]

theorem val_gadget_step {t i k τ : ℕ} (ht : t < T) (hi : i < width pat T) (hk : k < ncell p)
    (hτ : τ < ncell p ^ 3) :
    (circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ + 2)) =
      ((if τ = 0 then false else (circuit p pat T N).val y (addr p pat T (t + 1) i k
        (3 * (τ - 1) + 2))) || (decide (ruleIdx p τ = k) &&
        ((circuit p pat T N).val y (left p pat T t i (k₁ p τ)) &&
          (circuit p pat T N).val y (wire p pat T t i (k₂ p τ)) &&
          (circuit p pat T N).val y (right p pat T t i (k₃ p τ))))) := by
  have hG : 3 * τ + 2 < gsize p := by
    unfold gsize
    omega
  have hκ := ncell_pos p
  have h₁ : k₁ p τ < ncell p := div_lt_of_lt_cube hτ
  have h₂ : k₂ p τ < ncell p := Nat.mod_lt _ hκ
  have h₃ : k₃ p τ < ncell p := Nat.mod_lt _ hκ
  have hblock (r : ℕ) (hr : r < gsize p) : entry p pat T (addr p pat T (t + 1) i k r) =
      gadget p pat T t i k r (addr p pat T (t + 1) i k r) := by
    rw [entry_addr (by omega) hi hk hr]
    simp [blockEntry]
  have hv (r : ℕ) (hr : r < gsize p) : addr p pat T (t + 1) i k r < size p pat T :=
    addr_lt_size (by omega) hi hk hr
  have hA := two_lt_addr_succ (p := p) (pat := pat) (T := T) (t := t) (i := i) (k := k)
    (r := 3 * τ)
  -- the three nodes
  have e₀ : (circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ)) =
      ((circuit p pat T N).val y (left p pat T t i (k₁ p τ)) &&
        (circuit p pat T N).val y (wire p pat T t i (k₂ p τ))) := by
    have he := hblock (3 * τ) (by omega)
    simp only [gadget, show 3 * τ % 3 = 0 by omega, show 3 * τ / 3 = τ by omega,
      ↓reduceIte] at he
    exact val_gate y (hv _ (by omega)) he (left_lt_addr hi h₁) (wire_lt_addr hi h₂)
  have e₁ : (circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ + 1)) =
      ((circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ)) &&
        (circuit p pat T N).val y (right p pat T t i (k₃ p τ))) := by
    have he := hblock (3 * τ + 1) (by omega)
    have hsub : addr p pat T (t + 1) i k (3 * τ + 1) - 1 = addr p pat T (t + 1) i k (3 * τ) := by
      unfold addr
      omega
    simp only [gadget, show (3 * τ + 1) % 3 = 1 by omega, show (3 * τ + 1) / 3 = τ by omega,
      ↓reduceIte, show ¬ (1 = 0) by omega, hsub] at he
    exact val_gate y (hv _ (by omega)) he (by unfold addr; omega) (right_lt_addr hi h₃)
  have he := hblock (3 * τ + 2) hG
  have hsub₁ : addr p pat T (t + 1) i k (3 * τ + 2) - 1 = addr p pat T (t + 1) i k (3 * τ + 1) := by
    unfold addr
    omega
  simp only [gadget, show (3 * τ + 2) % 3 = 2 by omega, show (3 * τ + 2) / 3 = τ by omega,
    show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte, hsub₁] at he
  have hin₁ : (circuit p pat T N).val y
      (if τ = 0 then 0 else addr p pat T (t + 1) i k (3 * τ + 2) - 3) =
      (if τ = 0 then false else (circuit p pat T N).val y
        (addr p pat T (t + 1) i k (3 * (τ - 1) + 2))) := by
    split
    · exact val_zero y
    · next h0 =>
      have hsub₃ : addr p pat T (t + 1) i k (3 * τ + 2) - 3 =
          addr p pat T (t + 1) i k (3 * (τ - 1) + 2) := by
        unfold addr
        omega
      rw [hsub₃]
  have hin₂ : (circuit p pat T N).val y
      (if ruleIdx p τ = k then addr p pat T (t + 1) i k (3 * τ + 1) else 0) =
      (decide (ruleIdx p τ = k) &&
        (circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ + 1))) := by
    split
    · next h => simp [h]
    · next h => simp [h, val_zero]
  have hlt₁ : (if τ = 0 then 0 else addr p pat T (t + 1) i k (3 * τ + 2) - 3) <
      addr p pat T (t + 1) i k (3 * τ + 2) := by
    split <;> unfold addr <;> omega
  have hlt₂ : (if ruleIdx p τ = k then addr p pat T (t + 1) i k (3 * τ + 1) else 0) <
      addr p pat T (t + 1) i k (3 * τ + 2) := by
    split <;> unfold addr <;> omega
  rw [val_gate y (hv _ hG) he hlt₁ hlt₂, Bool.cond_false, hin₁, hin₂, e₁, e₀]

theorem val_gadget {t i k : ℕ} (ht : t < T) (hi : i < width pat T) (hk : k < ncell p) :
    ∀ τ, τ < ncell p ^ 3 → (circuit p pat T N).val y (addr p pat T (t + 1) i k (3 * τ + 2)) =
      (List.range (τ + 1)).any fun τ' => decide (ruleIdx p τ' = k) &&
        ((circuit p pat T N).val y (left p pat T t i (k₁ p τ')) &&
          (circuit p pat T N).val y (wire p pat T t i (k₂ p τ')) &&
          (circuit p pat T N).val y (right p pat T t i (k₃ p τ'))) := by
  intro τ hτ
  induction τ with
  | zero =>
    rw [val_gadget_step y ht hi hk hτ]
    simp
  | succ τ ih =>
    rw [val_gadget_step y ht hi hk hτ, any_range_succ, ← ih (by omega)]
    simp

theorem val_wire_succ {t : ℕ} (ht : t < T)
    (IH : ∀ i < width pat T, ∀ k < ncell p, (circuit p pat T N).val y (wire p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1))) = k))
    {i k : ℕ} (hi : i < width pat T) (hk : k < ncell p) :
    (circuit p pat T N).val y (wire p pat T (t + 1) i k) =
      decide (idx p (p.view (fill pat y) (t + 1) ((i : ℤ) - (T + 1))) = k) := by
  have hκ := ncell_pos p
  have hκ3 : 0 < ncell p ^ 3 := by positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c, p.view (fill pat y) t ((i : ℤ) - (T + 1) - 1) = c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, p.view (fill pat y) t ((i : ℤ) - (T + 1)) = c := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c, p.view (fill pat y) t ((i : ℤ) - (T + 1) + 1) = c := ⟨_, rfl⟩
  have h₁ := idx_lt p c₁
  have h₂ := idx_lt p c₂
  have h₃ := idx_lt p c₃
  have hτ : idx p c₁ * (ncell p * ncell p) + idx p c₂ * ncell p + idx p c₃ < ncell p ^ 3 := by
    have e₁ := mul_add_lt (G := ncell p) h₂ h₃
    have e₂ := mul_add_lt (G := ncell p * ncell p) h₁ e₁
    calc idx p c₁ * (ncell p * ncell p) + idx p c₂ * ncell p + idx p c₃
        = idx p c₁ * (ncell p * ncell p) + (idx p c₂ * ncell p + idx p c₃) := by ring
      _ < ncell p * (ncell p * ncell p) := e₂
      _ = ncell p ^ 3 := by ring
  obtain ⟨d₁, d₂, d₃⟩ := decode_triple (κ := ncell p) (a := idx p c₁) h₂ h₃
  have hw : wire p pat T (t + 1) i k = addr p pat T (t + 1) i k (3 * (ncell p ^ 3 - 1) + 2) := by
    rw [wire, gsize_sub_one]
  rw [hw, val_gadget y ht hi hk _ (by omega), show ncell p ^ 3 - 1 + 1 = ncell p ^ 3 by omega,
    any_range_eq hτ]
  · have hk₁ : k₁ p (idx p c₁ * (ncell p * ncell p) + idx p c₂ * ncell p + idx p c₃) =
        idx p c₁ := d₁
    have hk₂ : k₂ p (idx p c₁ * (ncell p * ncell p) + idx p c₂ * ncell p + idx p c₃) =
        idx p c₂ := d₂
    have hk₃ : k₃ p (idx p c₁ * (ncell p * ncell p) + idx p c₂ * ncell p + idx p c₃) =
        idx p c₃ := d₃
    rw [hk₁, hk₂, hk₃, val_left y IH ht.le hi h₁, IH i hi _ h₂, val_right y IH ht.le hi h₃,
      hc₁, hc₂, hc₃, p.view_succ, hc₁, hc₂, hc₃]
    simp only [decide_true, Bool.and_self, Bool.and_true]
    unfold ruleIdx
    rw [hk₁, hk₂, hk₃, cellOf_idx, cellOf_idx, cellOf_idx]
  · intro τ' hτ' hne
    have e₁ : k₁ p τ' < ncell p := div_lt_of_lt_cube hτ'
    have e₂ : k₂ p τ' < ncell p := Nat.mod_lt _ hκ
    have e₃ : k₃ p τ' < ncell p := Nat.mod_lt _ hκ
    rw [val_left y IH ht.le hi e₁, IH i hi _ e₂, val_right y IH ht.le hi e₃, hc₁, hc₂, hc₃]
    by_contra hf
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨-, ⟨f₁, f₂⟩, f₃⟩ := hf
    refine hne ?_
    rw [← encode_triple (ncell p) τ']
    change k₁ p τ' * (ncell p * ncell p) + k₂ p τ' * ncell p + k₃ p τ' = _
    rw [← f₁, ← f₂, ← f₃]

/-- **The wires are the cells of the tableau.** -/
theorem val_wire (hpat : ∀ j, Sum.inr j ∈ pat → j < N) :
    ∀ t ≤ T, ∀ i < width pat T, ∀ k < ncell p, (circuit p pat T N).val y (wire p pat T t i k) =
      decide (idx p (p.view (fill pat y) t ((i : ℤ) - (T + 1))) = k)
  | 0, _ => fun _ hi _ hk => val_wire_zero y hpat hi hk
  | t + 1, ht => fun _ hi _ hk =>
    val_wire_succ y (by omega) (val_wire hpat t (by omega)) hi hk

/-! ### The output -/

theorem val_chain_step (hpat : ∀ j, Sum.inr j ∈ pat → j < N) {i r : ℕ} (hi : i < width pat T)
    (hr : r < nstates p) : (circuit p pat T N).val y (fin2 p pat T i r) =
      ((if r = 0 then false else (circuit p pat T N).val y (fin2 p pat T i (r - 1))) ||
        decide (p.view (fill pat y) T ((i : ℤ) - (T + 1)) = (.one, some ⟨r, hr⟩))) := by
  have h2 := two_le_base2 p pat T
  have hv := fin2_lt_size (p := p) (pat := pat) (T := T) hi (by omega : r < nstates p + 2)
  have he := entry_fin2 (p := p) (pat := pat) (T := T) (i := i) (by omega : r < nstates p + 2)
  simp only [finalEntry, hr, ↓reduceDIte] at he
  have hk := idx_lt p (.one, some (⟨r, hr⟩ : p.State))
  have hlt₁ : (if r = 0 then 0 else fin2 p pat T i r - 1) < fin2 p pat T i r := by
    split <;> unfold fin2 <;> omega
  have hlt₂ : wire p pat T T i (idx p (.one, some (⟨r, hr⟩ : p.State))) < fin2 p pat T i r := by
    have := wire_lt_base2 (p := p) (pat := pat) (T := T) hi hk
    unfold fin2
    omega
  rw [val_gate y hv he hlt₁ hlt₂, Bool.cond_false, val_wire y hpat T le_rfl i hi _ hk,
    decide_idx_idx]
  congr 1
  split
  · exact val_zero y
  · rw [show fin2 p pat T i r - 1 = fin2 p pat T i (r - 1) by unfold fin2; omega]

theorem val_chain (hpat : ∀ j, Sum.inr j ∈ pat → j < N) {i : ℕ} (hi : i < width pat T) :
    ∀ r, r < nstates p → (circuit p pat T N).val y (fin2 p pat T i r) =
      decide (∃ q : p.State, q.val ≤ r ∧
        p.view (fill pat y) T ((i : ℤ) - (T + 1)) = (.one, some q))
  | 0, hr => by
    rw [val_chain_step y hpat hi hr]
    simp only [↓reduceIte, Bool.false_or]
    refine decide_eq_decide.mpr ⟨fun h => ⟨_, le_rfl, h⟩, fun ⟨q, hq, h⟩ => ?_⟩
    have : q = ⟨0, hr⟩ := Fin.ext (by change q.val = 0; omega)
    rwa [this] at h
  | r + 1, hr => by
    rw [val_chain_step y hpat hi hr]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [val_chain hpat hi r (by omega), Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨q, hq, h⟩ | h)
      · exact ⟨q, by omega, h⟩
      · exact ⟨_, le_rfl, h⟩
    · rintro ⟨q, hq, h⟩
      rcases Nat.lt_or_ge q.val (r + 1) with hq' | hq'
      · exact Or.inl ⟨q, by omega, h⟩
      · have : q = ⟨r + 1, hr⟩ := Fin.ext (by change q.val = r + 1; omega)
        exact Or.inr (this ▸ h)

theorem val_and_node (hpat : ∀ j, Sum.inr j ∈ pat → j < N) {i : ℕ} (hi : i < width pat T) :
    (circuit p pat T N).val y (fin2 p pat T i (nstates p)) =
      decide ((∃ q : p.State, p.view (fill pat y) T ((i : ℤ) - (T + 1)) = (.one, some q)) ∧
        p.view (fill pat y) T ((i : ℤ) - (T + 1) + 1) = (.blank, none)) := by
  have h2 := two_le_base2 p pat T
  have hQ : 0 < nstates p := Nat.succ_pos _
  have he := entry_fin2 (p := p) (pat := pat) (T := T) (i := i)
    (by omega : nstates p < nstates p + 2)
  have hsub : fin2 p pat T i (nstates p) - 1 = fin2 p pat T i (nstates p - 1) := by
    unfold fin2
    omega
  simp only [finalEntry, lt_irrefl, ↓reduceDIte, ↓reduceIte, hsub] at he
  have hb := idx_lt p (.blank, none)
  have hlt : right p pat T T i (idx p (.blank, none)) < fin2 p pat T i (nstates p) := by
    have := right_lt_base2 (p := p) (pat := pat) (T := T) hi hb
    unfold fin2
    omega
  rw [val_gate y (fin2_lt_size hi (by omega)) he (by unfold fin2; omega) hlt, Bool.cond_true,
    val_chain y hpat hi _ (by omega), val_right y (val_wire y hpat T le_rfl) le_rfl hi hb,
    decide_idx_idx, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q, -, h⟩, h'⟩
    exact ⟨⟨q, h⟩, h'⟩
  · rintro ⟨⟨q, h⟩, h'⟩
    exact ⟨⟨q, by have := q.isLt; unfold nstates; omega, h⟩, h'⟩

theorem val_acc_step {i : ℕ} (hi : i < width pat T) :
    (circuit p pat T N).val y (fin2 p pat T i (nstates p + 1)) =
      ((if i = 0 then false else (circuit p pat T N).val y (fin2 p pat T (i - 1) (nstates p + 1)))
        || (circuit p pat T N).val y (fin2 p pat T i (nstates p))) := by
  have h2 := two_le_base2 p pat T
  have he := entry_fin2 (p := p) (pat := pat) (T := T) (i := i)
    (by omega : nstates p + 1 < nstates p + 2)
  have hsub : fin2 p pat T i (nstates p + 1) - 1 = fin2 p pat T i (nstates p) := by
    unfold fin2
    omega
  simp only [finalEntry, show ¬ (nstates p + 1 < nstates p) by omega,
    show nstates p + 1 ≠ nstates p by omega, ↓reduceDIte, ↓reduceIte, hsub] at he
  have hlt₁ : (if i = 0 then 0 else fin2 p pat T i (nstates p + 1) - (nstates p + 2)) <
      fin2 p pat T i (nstates p + 1) := by
    split
    · unfold fin2
      omega
    · next h0 =>
      unfold fin2
      have : nstates p + 2 ≤ i * (nstates p + 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  rw [val_gate y (fin2_lt_size hi (by omega)) he hlt₁ (by unfold fin2; omega), Bool.cond_false]
  congr 1
  split
  · exact val_zero y
  · next h0 =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel, show fin2 p pat T (i' + 1) (nstates p + 1) - (nstates p + 2) =
      fin2 p pat T i' (nstates p + 1) by unfold fin2; rw [add_mul, one_mul]; omega]

theorem val_acc (hpat : ∀ j, Sum.inr j ∈ pat → j < N) :
    ∀ i < width pat T, (circuit p pat T N).val y (fin2 p pat T i (nstates p + 1)) =
      decide (∃ i' ≤ i, (∃ q : p.State,
        p.view (fill pat y) T ((i' : ℤ) - (T + 1)) = (.one, some q)) ∧
        p.view (fill pat y) T ((i' : ℤ) - (T + 1) + 1) = (.blank, none))
  | 0, hi => by
    rw [val_acc_step y hi]
    simp only [↓reduceIte, Bool.false_or]
    rw [val_and_node y hpat hi]
    refine decide_eq_decide.mpr ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨i', hi', h⟩ => ?_⟩
    obtain rfl : i' = 0 := by omega
    exact h
  | i + 1, hi => by
    rw [val_acc_step y hi]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [val_acc hpat i (by omega), val_and_node y hpat hi, Bool.eq_iff_iff, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨i', hi', h⟩ | h)
      · exact ⟨i', by omega, h⟩
      · exact ⟨i + 1, le_rfl, h⟩
    · rintro ⟨i', hi', h⟩
      rcases Nat.lt_or_ge i' (i + 1) with h' | h'
      · exact Or.inl ⟨i', by omega, h⟩
      · obtain rfl : i' = i + 1 := by omega
        exact Or.inr h

theorem output_eq : ((circuit p pat T N).output : ℕ) =
    fin2 p pat T (width pat T - 1) (nstates p + 1) := by
  have hw := width_pos pat T
  change size p pat T - 1 = _
  obtain ⟨W, hW⟩ : ∃ W, width pat T = W + 1 := ⟨width pat T - 1, by omega⟩
  unfold size fin2
  rw [hW, add_mul, one_mul, Nat.add_sub_cancel]
  omega

/-- **The theorem of Cook and Levin**: the circuit outputs what the program outputs within `T`
steps on the input word. -/
theorem eval_circuit (hpat : ∀ j, Sum.inr j ∈ pat → j < N) {b : Bool}
    (h : p.Outputs zeros (fill pat y) zeros T [b]) : (circuit p pat T N).eval y = b := by
  have hw := width_pos pat T
  rw [Circuit.eval_eq_val, output_eq, val_acc y hpat _ (by omega), Bool.eq_iff_iff,
    decide_eq_true_eq, ← p.output_iff h]
  constructor
  · rintro ⟨i', -, ⟨q, hq⟩, h'⟩
    exact ⟨_, q, hq, h'⟩
  · rintro ⟨a, q, hq, h'⟩
    have hin : -(T : ℤ) ≤ a ∧ a ≤ (fill pat y).length + T := by
      by_contra hc
      have := p.view_far (fill pat y) T a (by omega)
      rw [this] at hq
      cases hq
    rw [length_fill] at hin
    refine ⟨(a + (T + 1)).toNat, ?_, ⟨q, ?_⟩, ?_⟩
    · unfold width
      omega
    · rwa [show (((a + (T + 1)).toNat : ℕ) : ℤ) - (T + 1) = a by omega]
    · rwa [show (((a + (T + 1)).toNat : ℕ) : ℤ) - (T + 1) = a by omega]

/-! ### Polynomial-time relations -/

/-- The pattern of the code of a pair `(x, y)`, where `x` has the code `u` and `y` is a word of
`n` bits. -/
def patOf (u : List Bool) (n : ℕ) : List (Bool ⊕ ℕ) :=
  (double u).map Sum.inl ++ ([Sum.inl false] ++ (((List.range n).flatMap fun j =>
    [Sum.inl true, Sum.inl true, Sum.inr j, Sum.inl false]) ++ [Sum.inl false]))

theorem encList_bool (l : List Bool) :
    encList l = l.flatMap (fun a => [true, true, a, false]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [encList, pack, ih]
    rfl

theorem fill_patOf (u : List Bool) {n : ℕ} (y : Word n) :
    fill (patOf u n) y = pack u (encList (Word.list y)) := by
  have hmap : (List.range n).map (fun j => if h : j < n then y ⟨j, h⟩ else false) =
      Word.list y := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, Word.list, List.getElem_ofFn]
    simp only [List.length_map, List.length_range] at h₁
    simp [h₁]
  rw [encList_bool, ← hmap, pack, fill, patOf]
  simp only [List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
  congr 1
  · unfold double
    simp [List.map_flatMap]

theorem length_encList_bool (l : List Bool) : (encList l).length = 4 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (true :: pack [a] (encList l)).length = _
    rw [List.length_cons, length_pack, ih]
    simp only [List.length_cons, List.length_nil]
    ring

theorem mem_patOf {u : List Bool} {n j : ℕ} (h : Sum.inr j ∈ patOf u n) : j < n := by
  unfold patOf at h
  rw [List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with h | h | h | h
  · simp at h
  · simp at h
  · obtain ⟨j', hj', h⟩ := List.mem_flatMap.mp h
    have h' : j = j' := by simpa using h
    rw [h']
    exact List.mem_range.mp hj'
  · simp at h

/-- **The theorem of Cook and Levin** for a polynomial-time relation: the circuit computed from
the code of `x` and a length `n` accepts exactly the words `y` of `n` bits with `R x y`. -/
theorem exists_circuit {X : Type} [Coded X] {R : X → List Bool → Bool}
    (hR : PolyTime fun z : X × List Bool => R z.1 z.2) :
    ∃ (p : Machine.Program) (k : ℕ), ∀ (x : X) (n : ℕ) (y : Word n),
      (circuit p (patOf (enc x) n) ((2 * Machine.size x + 4 * n + 4) ^ k) n).eval y =
        R x (Word.list y) := by
  obtain ⟨p, k, hp⟩ := hR
  refine ⟨p, k, fun x n y => eval_circuit y (fun j hj => mem_patOf hj) ?_⟩
  have h := hp zeros zeros (x, Word.list y)
  have henc : enc (x, Word.list y) = fill (patOf (enc x) n) y := by
    rw [fill_patOf]
    rfl
  have hsize : Machine.size (x, Word.list y) + 2 = 2 * Machine.size x + 4 * n + 4 := by
    change (pack (enc x) (encList (Word.list y))).length + 2 = _
    rw [pack, List.length_append, length_double, List.length_cons, length_encList_bool,
      Word.length_list]
    unfold Machine.size
    ring
  rw [henc, hsize] at h
  exact h

end TrulyConcurrentDebate.CookLevin
