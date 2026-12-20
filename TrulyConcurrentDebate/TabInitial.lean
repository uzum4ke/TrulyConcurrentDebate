module

public import TrulyConcurrentDebate.TabHonest
public import TrulyConcurrentDebate.CircuitFeasible
public import TrulyConcurrentDebate.InitialGraph

/-!
# The table of the first graph of a circuit

The first graph of a circuit (`NGraph.initial`) has a vertex for each node and each input bit, two
edges at each node, a loop at the output and a loop at each input bit. Its table is computed from
the entries of the circuit, and so is the table of its honest assignment, from the values of the
nodes, which are computed node by node.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Machine

/-- Case analysis on an entry of a circuit. -/
def entryElim {β : Type*} (f : ℕ → Bool → β) (g : Bool → β) (h : Bool → ℕ → ℕ → β) :
    Entry → β
  | .inl (j, b) => f j b
  | .inr (.inl b) => g b
  | .inr (.inr (c, (a, b))) => h c a b

/-- The constraint at a literal. -/
def litCon (b : Bool) : Con := fun α β => α 0 == (β 0 == b)

/-- The constraint at a constant. -/
def constCon (b : Bool) : Con := fun α _ => α 0 == b

/-- The constraint at a gate, AND for `true` and OR for `false`, on the edge to input `s`. -/
def gateCon (g s : Bool) : Con :=
  fun α β => (α 0 == bif g then α 1 && α 2 else α 1 || α 2) && ((if s then α 2 else α 1) == β 0)

/-- An input word from a list. -/
def inWord (N : ℕ) (y : List Bool) : Word N := fun j => y.getD j false

namespace Tab0

variable (N size : ℕ) (e : ℕ → Entry)

/-- The far end of edge `s` at node `v`. -/
def farD (v : ℕ) (s : Bool) : ℕ :=
  entryElim (fun j _ => if j < N then size + j else v) (fun _ => v)
    (fun _ a b => if a < v ∧ b < v then (if s then b else a) else v) (e v)

/-- The constraint of edge `s` at node `v`. -/
def conD (v : ℕ) (s : Bool) : FCode Con :=
  ⟨entryElim (fun j b => if j < N then litCon b else constCon false) (fun b => constCon b)
    (fun g a b => if a < v ∧ b < v then gateCon g s else constCon false) (e v)⟩

/-- Edge `i` of the first graph. -/
def edge0D (out i : ℕ) : ℕ × ℕ × FCode Con :=
  if i < size * 2 then (i / 2, farD N size e (i / 2) (i % 2 == 1), conD N e (i / 2) (i % 2 == 1))
  else if i = size * 2 then (out, out, ⟨fun α _ => α 0⟩)
  else (size + (i - size * 2 - 1), size + (i - size * 2 - 1), ⟨fun _ _ => true⟩)

/-- **The table of the first graph** of the circuit with entries `e`. -/
def initTab (out : ℕ) : Tab :=
  ((N, size + N, size * 2 + (N + 1), 1),
    ((List.range (size * 2 + (N + 1))).map (edge0D N size e out),
      (List.range (N * 1)).map fun c => size + c))

/-- The value of node `v`, from the input and the values of the earlier nodes. -/
def nodeValD (v : ℕ) (y acc : List Bool) : Bool :=
  entryElim (fun j b => if j < N then (y.getD j false == b) else false) (fun b => b)
    (fun g a b => if a < v ∧ b < v then
      (bif g then acc.getD a false && acc.getD b false else acc.getD a false || acc.getD b false)
      else false) (e v)

/-- The values of the nodes. -/
def valsD (y : List Bool) : List Bool :=
  (List.range size).foldl (fun acc v => acc ++ [nodeValD N e v y acc]) []

/-- The values at the inputs of a gate. -/
def argsD (v : ℕ) (vals : List Bool) : Bool × Bool :=
  entryElim (fun _ _ => (false, false)) (fun _ => (false, false))
    (fun _ a b => if a < v ∧ b < v then (vals.getD a false, vals.getD b false) else (false, false))
    (e v)

/-- The value of a node with the values of its inputs. -/
def bitsD (x a b : Bool) : FCode Bits := ⟨fun i => if i = 1 then a else if i = 2 then b else x⟩

/-- **The table of the honest assignment of the first graph.** -/
def honest0D (y : List Bool) : List (FCode Bits) :=
  (List.range (size + N)).map fun u => if u < size then
      bitsD ((valsD N size e y).getD u false) (argsD e u (valsD N size e y)).1
        (argsD e u (valsD N size e y)).2
    else ⟨fun _ => y.getD (u - size) false⟩

end Tab0

/-! ### The tables agree with the first graph -/

namespace Tab0

open NGraph Initial

variable {N size : ℕ} {e : ℕ → Entry} {out : Fin size}

theorem edgeEquiv0_inl (v : Fin (Circuit.ofFn N size e out).size) (s : Bool) :
    (edgeEquiv0 (Circuit.ofFn N size e out) (.inl (v, s))).val = s.toNat + 2 * v.val := by
  cases s <;> simp [edgeEquiv0, finTwoEquiv]

theorem edgeEquiv0_none : (edgeEquiv0 (Circuit.ofFn N size e out) (.inr none)).val = size * 2 := by
  simp [edgeEquiv0]; rfl

theorem edgeEquiv0_some (j : Fin N) :
    (edgeEquiv0 (Circuit.ofFn N size e out) (.inr (some j))).val = size * 2 + (j.val + 1) := by
  simp [edgeEquiv0]; rfl

theorem edge0D_eq (d : Edge (Circuit.ofFn N size e out)) :
    edge0D N size e out.val (edgeEquiv0 (Circuit.ofFn N size e out) d).val =
      ((finSumFinEquiv ((Initial.graph (Circuit.ofFn N size e out)).src d)).val,
        (finSumFinEquiv ((Initial.graph (Circuit.ofFn N size e out)).tgt d)).val,
        ⟨(Initial.graph (Circuit.ofFn N size e out)).con d⟩) := by
  rcases d with ⟨v, s⟩ | _ | j
  · rw [edgeEquiv0_inl]
    have hv : v.val < size := v.isLt
    have h₁ : s.toNat + 2 * v.val < size * 2 := by have := Bool.toNat_le s; omega
    have h₂ : (s.toNat + 2 * v.val) / 2 = v.val := add_mul_div_of_lt (Bool.toNat_lt s)
    have h₃ : ((s.toNat + 2 * v.val) % 2 == 1) = s := by
      rw [add_mul_mod_of_lt (Bool.toNat_lt s)]; cases s <;> rfl
    simp only [edge0D, h₁, ↓reduceIte, h₂, h₃]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [farD, Initial.graph, far, Circuit.ofFn]
      rcases he : e v.val with ⟨j, b⟩ | b | ⟨g, a, b⟩
      · by_cases hj : j < N <;> simp [entryElim, Circuit.nodeOf, hj] <;> rfl
      · simp [entryElim, Circuit.nodeOf]; rfl
      · by_cases hab : a < v.val ∧ b < v.val
        · cases g <;> cases s <;> simp [entryElim, Circuit.nodeOf, hab] <;> rfl
        · simp [entryElim, Circuit.nodeOf, hab]; rfl
    · simp only [conD, Initial.graph, FCode.mk.injEq]
      funext α β
      simp only [Initial.check, Circuit.ofFn]
      rcases he : e v.val with ⟨j, b⟩ | b | ⟨g, a, b⟩
      · by_cases hj : j < N <;> simp [entryElim, Circuit.nodeOf, hj, litCon, constCon]
      · simp [entryElim, Circuit.nodeOf, constCon]
      · by_cases hab : a < v.val ∧ b < v.val
        · cases g <;> simp [entryElim, Circuit.nodeOf, hab, gateCon]
        · simp [entryElim, Circuit.nodeOf, hab, constCon]
  · rw [edgeEquiv0_none]
    simp only [edge0D, lt_irrefl, ↓reduceIte]
    rfl
  · rw [edgeEquiv0_some]
    simp only [edge0D, show ¬ size * 2 + (j.val + 1) < size * 2 by omega,
      show size * 2 + (j.val + 1) ≠ size * 2 by omega, ↓reduceIte,
      show size * 2 + (j.val + 1) - size * 2 - 1 = j.val by omega]
    rfl

/-- **The table of the first graph** is computed from the entries. -/
theorem initTab_eq : initTab N size e out.val = (initial (Circuit.ofFn N size e out)).tab := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp only [initTab, tab, initial, List.length_map,
      List.length_range, List.length_ofFn]; rfl) fun i h₁ h₂ => ?_
    have hi : i < (initial (Circuit.ofFn N size e out)).nE := by simpa [tab] using h₂
    obtain ⟨d, hd⟩ := (edgeEquiv0 (Circuit.ofFn N size e out)).surjective ⟨i, hi⟩
    have hs : (edgeEquiv0 (Circuit.ofFn N size e out)).symm ⟨i, hi⟩ = d := by
      rw [← hd, Equiv.symm_apply_apply]
    have hi' : i = (edgeEquiv0 (Circuit.ofFn N size e out) d).val := by rw [hd]
    simp only [initTab, tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    conv_lhs => rw [hi']
    rw [edge0D_eq]
    simp only [initial, CGraph.relabel, hs]
  · refine List.ext_getElem (by simp [initTab, tab, initial]) fun c h₁ h₂ => ?_
    simp only [initTab, tab, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hc : ((finProdFinEquiv.symm ⟨c, by simpa [tab, initial] using h₂⟩ : Fin N × Fin 1).1 :
        ℕ) = c := by
      simp [finProdFinEquiv]
    simp only [initial, CGraph.relabel, Initial.graph, Equiv.refl_symm, Equiv.refl_apply,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact (congrArg (fun t => size + t) hc).symm

theorem val_invalid_lit (z : Word N) {v : ℕ} (hv : v < size) {j : ℕ} {b : Bool}
    (he : e v = .inl (j, b)) (hj : ¬ j < N) : (Circuit.ofFn N size e out).val z v = false := by
  have hv' : v < (Circuit.ofFn N size e out).size := hv
  simp only [Circuit.val, hv', ↓reduceDIte]
  rw [Circuit.evalAt]
  simp [Circuit.ofFn, he, Circuit.nodeOf, hj]

theorem val_invalid_gate (z : Word N) {v : ℕ} (hv : v < size) {g : Bool} {a b : ℕ}
    (he : e v = .inr (.inr (g, (a, b)))) (hab : ¬ (a < v ∧ b < v)) :
    (Circuit.ofFn N size e out).val z v = false := by
  have hv' : v < (Circuit.ofFn N size e out).size := hv
  simp only [Circuit.val, hv', ↓reduceDIte]
  rw [Circuit.evalAt]
  simp [Circuit.ofFn, he, Circuit.nodeOf, hab]

theorem nodeValD_eq (y : List Bool) {v : ℕ} (hv : v < size) (acc : List Bool)
    (hacc : ∀ a < v, acc.getD a false = (Circuit.ofFn N size e out).val (inWord N y) a) :
    nodeValD N e v y acc = (Circuit.ofFn N size e out).val (inWord N y) v := by
  unfold nodeValD
  rcases he : e v with ⟨j, b⟩ | b | ⟨g, a, b⟩
  · by_cases hj : j < N
    · rw [Circuit.val_lit (inWord N y) hv he hj]
      simp [entryElim, hj, inWord]
    · rw [val_invalid_lit (inWord N y) hv he hj]
      simp [entryElim, hj]
  · rw [Circuit.val_const (inWord N y) hv he]
    rfl
  · by_cases hab : a < v ∧ b < v
    · cases g
      · rw [Circuit.val_or (inWord N y) hv he hab.1 hab.2, ← hacc a hab.1, ← hacc b hab.2]
        simp only [entryElim, hab.1, hab.2, and_self, ↓reduceIte, Bool.cond_false]
      · rw [Circuit.val_and (inWord N y) hv he hab.1 hab.2, ← hacc a hab.1, ← hacc b hab.2]
        simp only [entryElim, hab.1, hab.2, and_self, ↓reduceIte, Bool.cond_true]
    · rw [val_invalid_gate (inWord N y) hv he hab]
      simp [entryElim, hab]

theorem foldl_vals (y : List Bool) (k : ℕ) (hk : k ≤ size) :
    (List.range k).foldl (fun acc v => acc ++ [nodeValD N e v y acc]) [] =
      List.ofFn fun v : Fin k => (Circuit.ofFn N size e out).val (inWord N y) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      List.ofFn_succ_last]
    congr 2
    refine nodeValD_eq y (by omega) _ fun a ha => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using ha)]
    simp

theorem valsD_eq (y : List Bool) : valsD N size e y =
    List.ofFn fun v : Fin size => (Circuit.ofFn N size e out).val (inWord N y) v :=
  foldl_vals y size le_rfl

theorem getD_valsD (y : List Bool) {u : ℕ} (hu : u < size) :
    (valsD N size e y).getD u false =
      (Circuit.ofFn N size e out).evalAt (inWord N y) ⟨u, hu⟩ := by
  rw [valsD_eq (out := out), List.getD_eq_getElem _ _ (by simpa using hu)]
  simp only [List.getElem_ofFn, Circuit.val,
    show u < (Circuit.ofFn N size e out).size from hu, ↓reduceDIte]

theorem argsD_eq (y : List Bool) {u : ℕ} (hu : u < size) :
    argsD e u (valsD N size e y) = Initial.args (C := Circuit.ofFn N size e out) (inWord N y)
      ⟨u, hu⟩ := by
  unfold argsD Initial.args
  simp only [Circuit.ofFn]
  rcases he : e u with ⟨j, b⟩ | b | ⟨g, a, b⟩
  · by_cases hj : j < N <;> simp [entryElim, Circuit.nodeOf, hj]
  · simp [entryElim, Circuit.nodeOf]
  · by_cases hab : a < u ∧ b < u
    · have ha := getD_valsD (N := N) (e := e) (out := out) y (lt_trans hab.1 hu)
      have hb := getD_valsD (N := N) (e := e) (out := out) y (lt_trans hab.2 hu)
      simp only [Circuit.ofFn] at ha hb
      simp only [entryElim, hab.1, hab.2, and_self, ↓reduceIte, ha, hb]
      cases g <;> simp [Circuit.nodeOf, hab]
    · simp [entryElim, Circuit.nodeOf, hab]

/-- **The table of the honest assignment of the first graph** is computed from the entries. -/
theorem honest0D_eq (y : List Bool) :
    honest0D N size e y = sTab (Initial.honest (C := Circuit.ofFn N size e out) (inWord N y) ∘
      finSumFinEquiv.symm) := by
  refine List.ext_getElem (by simp [honest0D, length_sTab]; rfl) fun u h₁ h₂ => ?_
  simp only [honest0D, List.getElem_map, List.getElem_range, sTab, List.getElem_ofFn,
    Function.comp_apply]
  have hu' : u < (Circuit.ofFn N size e out).size + N :=
    (by simpa [honest0D] using h₁ : u < size + N)
  by_cases hu : u < size
  · have hs : (finSumFinEquiv.symm (⟨u, hu'⟩ : Fin ((Circuit.ofFn N size e out).size + N)) :
        Fin (Circuit.ofFn N size e out).size ⊕ Fin N) = .inl ⟨u, hu⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [hu, ↓reduceIte]
    rw [hs]
    simp only [bitsD, Initial.honest, getD_valsD (out := out) y hu, argsD_eq (out := out) y hu]
  · have hs : (finSumFinEquiv.symm (⟨u, hu'⟩ : Fin ((Circuit.ofFn N size e out).size + N)) :
        Fin (Circuit.ofFn N size e out).size ⊕ Fin N) = .inr ⟨u - size, by
          change u < size + N at hu'; omega⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
        change u = size + (u - size)
        omega)
    simp only [hu, ↓reduceIte]
    rw [hs]
    rfl

theorem conD_eq (v : ℕ) (s : Bool) : conD N e v s =
    entryElim (fun j b => if j < N then ⟨litCon b⟩ else ⟨constCon false⟩) (fun b => ⟨constCon b⟩)
      (fun g a b => if a < v ∧ b < v then ⟨gateCon g s⟩ else ⟨constCon false⟩) (e v) := by
  unfold conD
  generalize e v = E
  rcases E with ⟨j, b⟩ | b | ⟨g, a, b⟩
  · by_cases hj : j < N <;> simp [entryElim, hj]
  · rfl
  · by_cases hab : a < v ∧ b < v <;> simp [entryElim, hab]

end Tab0

/-! ### Polynomial time -/

theorem length_foldl_snoc {β : Type} (f : List Bool → β → Bool) (l : List β)
    (acc : List Bool) : (l.foldl (fun acc v => acc ++ [f acc v]) acc).length =
      acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

section Feasible

variable {α : Type} [Coded α]

theorem feasible_entryElim {β : Type} [Coded β] {en : Memory × α → Entry}
    {f : Memory × α → ℕ → Bool → β} {g : Memory × α → Bool → β}
    {h : Memory × α → Bool → ℕ → ℕ → β} (hen : Feasible en)
    (hf : Feasible fun y : Memory × (α × (ℕ × Bool)) => f (y.1, y.2.1) y.2.2.1 y.2.2.2)
    (hg : Feasible fun y : Memory × (α × Bool) => g (y.1, y.2.1) y.2.2)
    (hh : Feasible fun y : Memory × (α × (Bool × (ℕ × ℕ))) =>
      h (y.1, y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2) :
    Feasible fun x => entryElim (f x) (g x) (h x) (en x) := by
  have hi : Feasible fun y : Memory × (α × (Bool ⊕ (Bool × (ℕ × ℕ)))) =>
      Sum.elim (fun b => g (y.1, y.2.1) b) (fun c => h (y.1, y.2.1) c.1 c.2.1 c.2.2) y.2.2 :=
    Feasible.sumElim hg hh (e := fun y : Memory × (α × (Bool ⊕ (Bool × (ℕ × ℕ)))) => y.2.1)
      (by fun_prop) (by fun_prop)
  have ho := Feasible.sumElim hf hi (e := fun x : Memory × α => x.2) (by fun_prop) hen
  refine ho.of_eq fun x => ?_
  generalize en x = E
  rcases E with ⟨j, b⟩ | b | ⟨c, a, b⟩ <;> rfl

theorem feasible_fcodeBool {X : Type} [Fintype X] [Inhabited X] {b : Memory × α → Bool}
    (hb : Feasible b) (φ : Bool → X) : Feasible fun x => (⟨φ (b x)⟩ : FCode X) :=
  hb.bounded (fun b => (⟨φ b⟩ : FCode X)) 1 fun _ => le_of_eq (size_bool _)

namespace Tab0

variable {N size out : Memory × α → ℕ} {e : Memory × α → ℕ → Entry}

theorem feasible_e (he : Feasible fun y : Memory × (α × ℕ) => e (y.1, y.2.1) y.2.2)
    {v : Memory × α → ℕ} (hv : Feasible v) : Feasible fun x => e x (v x) :=
  (he.comp (f := fun x : Memory × α => (x.2, v x)) (by fun_prop)).of_eq fun _ => rfl

variable (hN : Feasible N) (hsize : Feasible size)
  (he : Feasible fun y : Memory × (α × ℕ) => e (y.1, y.2.1) y.2.2)
include hN hsize he

theorem feasible_farD {v : Memory × α → ℕ} {s : Memory × α → Bool} (hv : Feasible v)
    (hs : Feasible s) : Feasible fun x => farD (N x) (size x) (e x) (v x) (s x) := by
  unfold farD
  refine feasible_entryElim (feasible_e he hv) ?_ hv.under ?_
  · exact Feasible.ite (Feasible.decide_lt (by fun_prop) hN.under)
      ((hsize.under).add (by fun_prop)) hv.under
  · exact Feasible.ite (Feasible.decide_and (Feasible.decide_lt (by fun_prop) hv.under)
      (Feasible.decide_lt (by fun_prop) hv.under))
      (Feasible.ite (Feasible.decide_eq_true hs.under) (by fun_prop) (by fun_prop)) hv.under

omit hsize in
theorem feasible_conD {v : Memory × α → ℕ} {s : Memory × α → Bool} (hv : Feasible v)
    (hs : Feasible s) : Feasible fun x => conD (N x) (e x) (v x) (s x) := by
  simp only [conD_eq]
  refine feasible_entryElim (feasible_e he hv) ?_ ?_ ?_
  · exact Feasible.ite (Feasible.decide_lt (by fun_prop) hN.under)
      (feasible_fcodeBool (by fun_prop) litCon) (.const _)
  · exact feasible_fcodeBool (by fun_prop) constCon
  · refine Feasible.ite (Feasible.decide_and (Feasible.decide_lt (by fun_prop) hv.under)
      (Feasible.decide_lt (by fun_prop) hv.under)) ?_ (.const _)
    have hp : Feasible fun y : Memory × (α × (Bool × (ℕ × ℕ))) => (y.2.2.1, s (y.1, y.2.1)) :=
      Feasible.pair (by fun_prop) hs.under
    exact hp.bounded (fun p => (⟨gateCon p.1 p.2⟩ : FCode Con)) 4 fun _ => by simp

theorem feasible_edge0D {i : Memory × α → ℕ} (hout : Feasible out) (hi : Feasible i) :
    Feasible fun x => edge0D (N x) (size x) (e x) (out x) (i x) := by
  unfold edge0D
  have h2 : Feasible fun x => i x / 2 := hi.div (.const 2)
  have hs : Feasible fun x => (i x % 2 == 1) := Feasible.beq (hi.mod (.const 2)) (.const 1)
  refine Feasible.ite (Feasible.decide_lt hi (hsize.mul (.const 2)))
    (h2.pair ((feasible_farD hN hsize he h2 hs).pair (feasible_conD hN he h2 hs)))
    (Feasible.ite (Feasible.decide_natEq hi (hsize.mul (.const 2))) (by fun_prop) ?_)
  have hj : Feasible fun x => size x + (i x - size x * 2 - 1) := by fun_prop
  exact hj.pair (hj.pair (.const _))

/-- **The table of the first graph is computed in polynomial time.** -/
theorem feasible_initTab (hout : Feasible out) :
    Feasible fun x => initTab (N x) (size x) (e x) (out x) := by
  unfold initTab
  have h₁ := Feasible.map (f := fun x i => edge0D (N x) (size x) (e x) (out x) i)
    (feasible_edge0D hN.under hsize.under
      ((he.comp (f := fun y : Memory × ((α × ℕ) × ℕ) => (y.2.1.1, y.2.2)) (by fun_prop)).of_eq
        fun _ => rfl) hout.under (by fun_prop))
    (l := fun x => List.range (size x * 2 + (N x + 1))) (by fun_prop)
  have h₂ : Feasible fun x => (List.range (N x * 1)).map fun c => size x + c :=
    Feasible.map (f := fun x c => size x + c) (hsize.under.add (by fun_prop)) (by fun_prop)
  fun_prop

omit hsize in
theorem feasible_nodeValD {v : Memory × α → ℕ} {y acc : Memory × α → List Bool}
    (hv : Feasible v) (hy : Feasible y) (hacc : Feasible acc) :
    Feasible fun x => nodeValD (N x) (e x) (v x) (y x) (acc x) := by
  unfold nodeValD
  refine feasible_entryElim (feasible_e he hv) ?_ (by fun_prop) ?_
  · exact Feasible.ite (Feasible.decide_lt (by fun_prop) hN.under)
      (Feasible.beq (Feasible.getD hy.under (by fun_prop) (.const false)) (by fun_prop))
      (.const false)
  · refine Feasible.ite (Feasible.decide_and (Feasible.decide_lt (by fun_prop) hv.under)
      (Feasible.decide_lt (by fun_prop) hv.under)) ?_ (.const false)
    have ha : Feasible fun z : Memory × (α × (Bool × (ℕ × ℕ))) =>
        (acc (z.1, z.2.1)).getD z.2.2.2.1 false :=
      Feasible.getD hacc.under (by fun_prop) (.const false)
    have hb : Feasible fun z : Memory × (α × (Bool × (ℕ × ℕ))) =>
        (acc (z.1, z.2.1)).getD z.2.2.2.2 false :=
      Feasible.getD hacc.under (by fun_prop) (.const false)
    exact Feasible.cond (by fun_prop) (ha.and hb) (ha.or hb)

omit hsize in
theorem feasible_valsD {y : Memory × α → List Bool} (hsize : Feasible size) (hy : Feasible y) :
    Feasible fun x => valsD (N x) (size x) (e x) (y x) := by
  unfold valsD
  have he' : Feasible fun z : Memory × ((α × (List Bool × ℕ)) × ℕ) => e (z.1, z.2.1.1) z.2.2 :=
    (he.comp (f := fun z : Memory × ((α × (List Bool × ℕ)) × ℕ) => (z.2.1.1, z.2.2))
      (by fun_prop)).of_eq fun _ => rfl
  refine Feasible.foldl (h := fun x acc v => acc ++ [nodeValD (N x) (e x) v (y x) acc])
    ?_ (by fun_prop) (.const ([] : List Bool)) (fun x => 4 * size x + 1) (by fun_prop)
    fun x v hv => ?_
  · exact Feasible.append (by fun_prop)
      (Feasible.cons (feasible_nodeValD (e := fun w : Memory × (α × (List Bool × ℕ)) =>
        e (w.1, w.2.1)) hN.under he' (by fun_prop) hy.under (by fun_prop)) (.const []))
  · rw [size_bits, length_foldl_snoc]
    have := hv.length_le
    simp only [List.length_range, List.length_nil, zero_add] at this ⊢
    omega

omit hN hsize in
theorem feasible_argsD {v : Memory × α → ℕ} {vals : Memory × α → List Bool} (hv : Feasible v)
    (hvals : Feasible vals) : Feasible fun x => argsD (e x) (v x) (vals x) := by
  unfold argsD
  refine feasible_entryElim (feasible_e he hv) (.const _) (.const _) ?_
  exact Feasible.ite (Feasible.decide_and (Feasible.decide_lt (by fun_prop) hv.under)
      (Feasible.decide_lt (by fun_prop) hv.under))
    ((Feasible.getD hvals.under (by fun_prop) (.const false)).pair
      (Feasible.getD hvals.under (by fun_prop) (.const false))) (.const _)

omit hN hsize he in
theorem feasible_bitsD {a b c : Memory × α → Bool} (ha : Feasible a) (hb : Feasible b)
    (hc : Feasible c) : Feasible fun x => bitsD (a x) (b x) (c x) :=
  (ha.pair (hb.pair hc)).bounded (fun t => bitsD t.1 t.2.1 t.2.2) 7 fun _ => by simp

/-- **The table of the honest assignment of the first graph is computed in polynomial time.** -/
theorem feasible_honest0D {y : Memory × α → List Bool} (hy : Feasible y) :
    Feasible fun x => honest0D (N x) (size x) (e x) (y x) := by
  unfold honest0D
  have hv := (feasible_valsD hN he hsize hy).under (δ := ℕ)
  have he' : Feasible fun z : Memory × ((α × ℕ) × ℕ) => e (z.1, z.2.1.1) z.2.2 :=
    (he.comp (f := fun z : Memory × ((α × ℕ) × ℕ) => (z.2.1.1, z.2.2)) (by fun_prop)).of_eq
      fun _ => rfl
  have hA := feasible_argsD (e := fun w : Memory × (α × ℕ) => e (w.1, w.2.1)) he'
    (v := fun z : Memory × (α × ℕ) => z.2.2) (by fun_prop) hv
  refine Feasible.map (f := fun x u => if u < size x then
      bitsD ((valsD (N x) (size x) (e x) (y x)).getD u false)
        (argsD (e x) u (valsD (N x) (size x) (e x) (y x))).1
        (argsD (e x) u (valsD (N x) (size x) (e x) (y x))).2
      else ⟨fun _ => (y x).getD (u - size x) false⟩) ?_ (by fun_prop)
  refine Feasible.ite (Feasible.decide_lt (by fun_prop) hsize.under)
    (feasible_bitsD (Feasible.getD hv (by fun_prop) (.const false)) hA.fst hA.snd) ?_
  exact feasible_fcodeBool (Feasible.getD hy.under ((by fun_prop : Feasible fun z :
    Memory × (α × ℕ) => z.2.2).sub hsize.under) (.const false)) fun b _ => b

end Tab0

end Feasible

end TrulyConcurrentDebate.PCPP
