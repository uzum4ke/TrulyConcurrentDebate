module

public import TrulyConcurrentDebate.TabReduce

/-!
# Tables of graphs: expanderizing and powering

The expanderized graph of a round has the vertices `0, …, c² - 1` of a square. Its rotation map
(`rotXD`) and its constraints (`conXD`) are computed from the table of the old graph: the reduced
graph on the vertices below the number of ends, the Margulis–Gabber–Galil graph on all of them.

An edge of the powered graph is a vertex and a sequence of steps. Its far end is the end of a walk,
and its constraint depends only on the steps and on the *trace* of the walk: the port by which each
step arrives and the constraint on each step (`RCGraph.trace`, `power_con`). The trace has constant
length, so the constraint is a constant-size function of constant-size data.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset Machine Expander RGraph

/- The values of the powered graphs need large instances. -/
set_option synthInstance.maxSize 4096

/-! ### The trace of a walk -/

namespace RCGraph

variable {V M A R : Type*} {m : ℕ} (H : RCGraph V M A R m)

/-- The trace of a walk: for each step, the port by which it arrives and its constraint. -/
def trace : V → List M → List (M × (A → A → Bool))
  | _, [] => []
  | v, i :: l => ((H.rot (v, i)).2, H.con (v, i)) :: trace (H.head (v, i)) l

@[simp] theorem trace_nil (v : V) : H.trace v [] = [] := rfl

@[simp] theorem trace_cons (v : V) (i : M) (l : List M) :
    H.trace v (i :: l) = ((H.rot (v, i)).2, H.con (v, i)) :: H.trace (H.head (v, i)) l := rfl

theorem length_trace (v : V) (l : List M) : (H.trace v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem trace_append (v : V) (l l' : List M) :
    H.trace v (l ++ l') = H.trace v l ++ H.trace (H.walk v l) l' := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem revWalk_eq_trace (v : V) (l : List M) :
    H.revWalk v l = ((H.trace v l).map Prod.fst).reverse := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [trace_cons, List.map_cons, List.reverse_cons, ← ih]
    rfl

/-- The test of a step of a lazy walk, from the steps and the trace of the walk. -/
def checkT {n : ℕ} (w : List (Bool × M)) (tr : List (M × (A → A → Bool))) (i : ℕ)
    (a b : Short M n → A) : Bool :=
  match w.drop i with
  | (true, _) :: _ =>
    match tr.drop (nl (w.take i)).length with
    | (_, c) :: rest => c (a (.of (nl (w.take i)))) (b (.of ((rest.map Prod.fst).reverse)))
    | [] => true
  | _ => true

theorem check_eq {n : ℕ} (v : V) (w : List (Bool × M)) (i : ℕ) (a b : Short M n → A) :
    H.check v w i a b = checkT w (H.trace v (nl w)) i a b := by
  unfold check checkT
  rcases h : w.drop i with _ | ⟨⟨_ | _, j⟩, suf⟩
  · rfl
  · rfl
  · have hw : nl w = nl (w.take i) ++ j :: nl suf := by
      conv_lhs => rw [← List.take_append_drop i w, h]
      rw [nl_append, nl_cons_true]
    have hd : (H.trace v (nl w)).drop (nl (w.take i)).length =
        ((H.rot (H.walk v (nl (w.take i)), j)).2, H.con (H.walk v (nl (w.take i)), j)) ::
          H.trace (H.head (H.walk v (nl (w.take i)), j)) (nl suf) := by
      rw [hw, trace_append, List.drop_left' (length_trace _ _ _), trace_cons]
    simp only [hd, revWalk_eq_trace]

/-- The non-lazy steps that an edge of the powered graph walks. -/
def relevant {M : Type*} (T : ℕ) (s : Bool × (Fin (2 * T + 1) → Bool × M)) : List M :=
  nl (bif s.1 then (List.ofFn s.2).take T else List.ofFn s.2)

/-- **The constraint of an edge of the powered graph**, from its steps and its trace. -/
def powCon [DecidableEq A] (T Δ : ℕ) (s : Bool × (Fin (2 * T + 1) → Bool × M))
    (tr : List (M × (A → A → Bool))) (a b : Short M (T + Δ) → A) : Bool :=
  bif s.1 then decide (a (.of []) = b (.of ((tr.map Prod.fst).reverse)))
  else (List.range (2 * Δ + 1)).all fun k => checkT (List.ofFn s.2) tr (T - Δ + k) a b

theorem power_tgt [DecidableEq A] (T Δ : ℕ) (e : V × Bool × (Fin (2 * T + 1) → Bool × M)) :
    (H.power T Δ).tgt e = H.walk e.1 (relevant T e.2) := rfl

theorem power_con [DecidableEq A] (T Δ : ℕ) (e : V × Bool × (Fin (2 * T + 1) → Bool × M)) :
    (H.power T Δ).con e = powCon T Δ e.2 (H.trace e.1 (relevant T e.2)) := by
  obtain ⟨v, b, f⟩ := e
  funext a a'
  cases b
  · simp only [power, powCon, relevant, Bool.cond_false, check_eq]
  · simp only [power, powCon, relevant, Bool.cond_true, revWalk_eq_trace]
    congr

end RCGraph

/-! ### The expanderized graph on numbers -/

/-- The labels of the expanderized graphs. -/
abbrev XLabel := Option CGraph.Port ⊕ Fin 8

/-- The values of the powered graphs. -/
abbrev PowVal := Short XLabel (gapT + gapΔ) → Bits

/-- The constraints of the powered graphs. -/
abbrev PowCon := PowVal → PowVal → Bool

namespace Tab

variable (T : Tab)

/-- The side of the square of the expanderized graph. -/
def sD : ℕ := Margulis.side (NwD T)

/-- Whether a label is an edge of the reduced graph. -/
def isPadD (l : FCode XLabel) : Bool := l.val.isLeft

/-- The port of the reduced graph of a label. -/
def padPartD (l : FCode XLabel) : FCode (Option CGraph.Port) := ⟨l.val.elim id fun _ => none⟩

/-- A port of the reduced graph as a label. -/
def inlD (o : FCode (Option CGraph.Port)) : FCode XLabel := ⟨.inl o.val⟩

/-- The edge of the Margulis–Gabber–Galil graph of a label. -/
def mgD (l : FCode XLabel) : ℕ := l.val.elim (fun _ => 0) Fin.val

/-- The label at the other end of an edge of the Margulis–Gabber–Galil graph. -/
def partnerLabelD (l : FCode XLabel) : FCode XLabel :=
  ⟨l.val.elim .inl fun i => .inr (Margulis.partner i)⟩

/-- **The rotation map of the expanderized graph** on numbers. -/
def rotXD (z : ℕ) (l : FCode XLabel) : ℕ × FCode XLabel :=
  bif isPadD l then
    (if z < NwD T then ((drRotD T z (padPartD l)).1, inlD (drRotD T z (padPartD l)).2)
      else (z, l))
  else (Margulis.mstepD (sD T) (mgD l) z, partnerLabelD l)

/-- **The constraints of the expanderized graph** on numbers. -/
def conXD (z : ℕ) (l : FCode XLabel) : FCode Con :=
  bif isPadD l then (if z < NwD T then drConD T z (padPartD l) else ⟨fun _ _ => true⟩)
  else ⟨fun _ _ => true⟩

/-- One step of a walk with its trace. -/
def stepD (acc : ℕ × List (FCode XLabel × FCode Con)) (l : FCode XLabel) :
    ℕ × List (FCode XLabel × FCode Con) :=
  ((rotXD T acc.1 l).1, acc.2 ++ [((rotXD T acc.1 l).2, conXD T acc.1 l)])

/-- **A walk and its trace** on numbers. -/
def traceD (z : ℕ) (ls : List (FCode XLabel)) : ℕ × List (FCode XLabel × FCode Con) :=
  ls.foldl (stepD T) (z, [])

/-- The non-lazy steps of an edge of the powered graph. -/
def rlD (s : FCode Steps) : List (FCode XLabel) :=
  (RCGraph.relevant gapT s.val).map FCode.mk

/-- The constraint of an edge of the powered graph, from its steps and its trace. -/
noncomputable def powConD (s : FCode Steps) (tr : List (FCode XLabel × FCode Con)) :
    FCode PowCon :=
  ⟨RCGraph.powCon gapT gapΔ s.val (tr.map fun p => (p.1.val, p.2.val))⟩

/-- **An edge of the powered graph** on numbers: its far end and its constraint. -/
noncomputable def powEdgeD (z : ℕ) (s : FCode Steps) : ℕ × FCode PowCon :=
  ((traceD T z (rlD s)).1, powConD s (traceD T z (rlD s)).2)

end Tab

namespace NGraph

variable {m : ℕ} (H : NGraph m)

open Tab

/-- The number of ends of the cloned graph of a round. -/
abbrev nW : ℕ := (H.nE + m * (H.nR * H.clones)) * 2

/-- **The expanderized graph of a round**, before its loops. -/
noncomputable abbrev X := CGraph.expand (CGraph.prep H.graph H.clones H.ι) H.eW

/-- The numbering of the vertices of the expanderized graph. -/
abbrev xcode : Margulis.Pt (Margulis.side H.nW) ≃ Fin (Margulis.side H.nW * Margulis.side H.nW) :=
  Margulis.code H.nW

theorem sD_tab : sD H.tab = Margulis.side H.nW := rfl

theorem rotXD_tab (z : Margulis.Pt (Margulis.side H.nW)) (l : XLabel) :
    rotXD H.tab (H.xcode z).val ⟨l⟩ =
      ((H.xcode (H.X.rot (z, l)).1).val, ⟨(H.X.rot (z, l)).2⟩) := by
  rcases l with o | i
  · simp only [rotXD, isPadD, Sum.isLeft_inl, Bool.cond_true, padPartD, Sum.elim_inl, id,
      inlD, NwD_tab]
    by_cases hz : (H.xcode z).val < H.nW
    · have hv : (H.eW (H.eW.symm ⟨_, hz⟩)).val = (H.xcode z).val := by simp
      simp only [hz, ↓reduceIte]
      rw [← hv, drRotD_tab]
      simp [X, CGraph.expand, RCGraph.addVoid, RGraph.union, RCGraph.pad, RGraph.pad,
        RCGraph.expPad, hz, CGraph.prep, CGraph.reduce]
    · simp [hz, X, CGraph.expand, RCGraph.addVoid, RGraph.union, RCGraph.pad, RGraph.pad,
        RCGraph.expPad]
  · simp only [rotXD, isPadD, Sum.isLeft_inr, Bool.cond_false, mgD, Sum.elim_inr,
      partnerLabelD]
    simp [X, CGraph.expand, RCGraph.addVoid, RGraph.union, Margulis.graph, sD_tab,
      Margulis.code_step]

theorem conXD_tab (hH : H.Good) (z : Margulis.Pt (Margulis.side H.nW)) (l : XLabel) :
    conXD H.tab (H.xcode z).val ⟨l⟩ = ⟨H.X.con (z, l)⟩ := by
  rcases l with o | i
  · simp only [conXD, isPadD, Sum.isLeft_inl, Bool.cond_true, padPartD, Sum.elim_inl, id,
      NwD_tab]
    by_cases hz : (H.xcode z).val < H.nW
    · have hv : (H.eW (H.eW.symm ⟨_, hz⟩)).val = (H.xcode z).val := by simp
      simp only [hz, ↓reduceIte]
      rw [← hv, drConD_tab H hH]
      simp [X, CGraph.expand, RCGraph.addVoid, RCGraph.pad, RCGraph.expPad, hz, CGraph.prep,
        CGraph.reduce]
    · simp [hz, X, CGraph.expand, RCGraph.addVoid, RCGraph.pad, RCGraph.expPad]
  · simp only [conXD, isPadD, Sum.isLeft_inr, Bool.cond_false]
    simp [X, CGraph.expand, RCGraph.addVoid]

theorem foldl_stepD (hH : H.Good) (ls : List XLabel) (z : Margulis.Pt (Margulis.side H.nW))
    (acc : List (FCode XLabel × FCode Con)) :
    (ls.map FCode.mk).foldl (stepD H.tab) ((H.xcode z).val, acc) =
      ((H.xcode (H.X.walk z ls)).val,
        acc ++ (H.X.trace z ls).map fun p => ((⟨p.1⟩ : FCode XLabel), (⟨p.2⟩ : FCode Con))) := by
  induction ls generalizing z acc with
  | nil => simp
  | cons i ls ih =>
    rw [List.map_cons, List.foldl_cons]
    have h₁ : stepD H.tab ((H.xcode z).val, acc) ⟨i⟩ =
        ((H.xcode (H.X.rot (z, i)).1).val,
          acc ++ [((⟨(H.X.rot (z, i)).2⟩ : FCode XLabel), (⟨H.X.con (z, i)⟩ : FCode Con))]) := by
      simp only [stepD, rotXD_tab, conXD_tab H hH]
    rw [h₁, ih]
    simp [RGraph.walk_cons, RGraph.head, List.append_assoc]

/-- **A walk and its trace on numbers** agree with the walk and the trace in the expanderized
graph. -/
theorem traceD_tab (hH : H.Good) (z : Margulis.Pt (Margulis.side H.nW)) (ls : List XLabel) :
    traceD H.tab (H.xcode z).val (ls.map FCode.mk) =
      ((H.xcode (H.X.walk z ls)).val,
        (H.X.trace z ls).map fun p => ((⟨p.1⟩ : FCode XLabel), (⟨p.2⟩ : FCode Con))) := by
  rw [traceD, foldl_stepD H hH, List.nil_append]

/-- **An edge of the powered graph on numbers** agrees with the powered graph. -/
theorem powEdgeD_tab (hH : H.Good) (z : Margulis.Pt (Margulis.side H.nW)) (s : Steps) :
    powEdgeD H.tab (H.xcode z).val ⟨s⟩ =
      ((H.xcode ((H.X.power gapT gapΔ).tgt (z, s))).val, ⟨(H.X.power gapT gapΔ).con (z, s)⟩) := by
  have h := traceD_tab H hH z (RCGraph.relevant gapT s)
  have hid : ((fun p : FCode XLabel × FCode Con => (p.1.val, p.2.val)) ∘
      fun p : XLabel × Con => ((⟨p.1⟩ : FCode XLabel), (⟨p.2⟩ : FCode Con))) = id := rfl
  simp only [powEdgeD, rlD, h, powConD, List.map_map, hid, List.map_id, RCGraph.power_tgt,
    RCGraph.power_con]

end NGraph

/-! ### Polynomial time -/

namespace Tab

theorem kthD_le (T : Tab) (v k : ℕ) : kthD T v k ≤ NwD T := by
  unfold kthD
  rcases h : (List.range (NwD T)).find? _ with _ | i
  · simp
  · have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

theorem mstepD_lt {s : ℕ} (hs : 0 < s) (l c : ℕ) : Margulis.mstepD s l c < s * s := by
  unfold Margulis.mstepD
  have h₁ := Nat.mod_lt ((Margulis.stepPairD s l (c / s) (c % s)).2) hs
  have h₂ := Nat.mod_lt ((Margulis.stepPairD s l (c / s) (c % s)).1) hs
  generalize (Margulis.stepPairD s l (c / s) (c % s)).2 % s = a at h₁ ⊢
  generalize (Margulis.stepPairD s l (c / s) (c % s)).1 % s = b at h₂ ⊢
  nlinarith

/-- The bound on the vertices of the expanderized graph. -/
def zBound (T : Tab) : ℕ := NwD T + sD T * sD T

theorem rotXD_le (T : Tab) (z : ℕ) (l : FCode XLabel) :
    (rotXD T z l).1 ≤ max z (zBound T) := by
  unfold rotXD zBound
  cases isPadD l
  · simp only [Bool.cond_false]
    have := mstepD_lt (Nat.succ_pos _) (mgD l) z (s := sD T)
    unfold sD Margulis.side at *
    omega
  · simp only [Bool.cond_true]
    split
    · next hz =>
      unfold drRotD
      cases isNoneD (padPartD l)
      · simp only [Bool.cond_false]
        have := kthD_le T (endptD T z) (Margulis.foldRotD (degD T z) (rankD T z)
          (portI (padPartD l)) (portL (padPartD l))).1
        omega
      · simp only [Bool.cond_true]
        split <;> omega
    · omega

theorem foldl_stepD_le (T : Tab) (v : List (FCode XLabel)) (z : ℕ)
    (acc : List (FCode XLabel × FCode Con)) :
    (v.foldl (stepD T) (z, acc)).1 ≤ max z (zBound T) ∧
      (v.foldl (stepD T) (z, acc)).2.length = acc.length + v.length := by
  induction v generalizing z acc with
  | nil => simp
  | cons l v ih =>
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := ih (rotXD T z l).1 (acc ++ [((rotXD T z l).2, conXD T z l)])
    have := rotXD_le T z l
    refine ⟨h₁.trans (by omega), ?_⟩
    have hs : stepD T (z, acc) l = ((rotXD T z l).1, acc ++ [((rotXD T z l).2, conXD T z l)]) :=
      rfl
    rw [hs, h₂]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem length_traceD (T : Tab) (z : ℕ) (ls : List (FCode XLabel)) :
    (traceD T z ls).2.length = ls.length := by
  rw [traceD, (foldl_stepD_le T ls z []).2, List.length_nil, zero_add]

theorem length_relevant_le {M : Type*} (T : ℕ) (s : Bool × (Fin (2 * T + 1) → Bool × M)) :
    (RCGraph.relevant T s).length ≤ 2 * T + 1 := by
  unfold RCGraph.relevant
  refine (RGraph.length_nl_le _).trans ?_
  cases s.1
  · simp
  · simp only [Bool.cond_true, List.length_take, List.length_ofFn]
    omega

theorem length_rlD (s : FCode Steps) : (rlD s).length ≤ 2 * gapT + 1 := by
  unfold rlD
  rw [List.length_map]
  exact length_relevant_le gapT s.val

/-- The size of a pair of a label and a constraint. -/
noncomputable def pairBound : ℕ := 2 * Nat.card XLabel + Nat.card Con + 1

theorem size_fpair_le {X Y : Type} [Fintype X] [Fintype Y] (p : FCode X × FCode Y) :
    Machine.size p ≤ 2 * Nat.card X + Nat.card Y + 1 := by
  rw [size_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have := FCode.size_le p.1
  have := FCode.size_le p.2
  generalize Fintype.card X = a at *
  generalize Fintype.card Y = b at *
  omega

theorem size_pair_le (p : FCode XLabel × FCode Con) : Machine.size p ≤ pairBound :=
  size_fpair_le p

variable {α : Type} [Coded α] {T : Memory × α → Tab}

@[fun_prop] theorem feasible_sD (hT : Feasible T) : Feasible fun x => sD (T x) := by
  unfold sD; fun_prop

@[fun_prop] theorem feasible_zBound (hT : Feasible T) : Feasible fun x => zBound (T x) := by
  unfold zBound; fun_prop

variable {l : Memory × α → FCode XLabel}

@[fun_prop] theorem feasible_isPadD (hl : Feasible l) : Feasible fun x => isPadD (l x) :=
  hl.fcode Sum.isLeft

@[fun_prop] theorem feasible_padPartD (hl : Feasible l) : Feasible fun x => padPartD (l x) :=
  hl.fcode fun l => (⟨l.elim id fun _ => none⟩ : FCode (Option CGraph.Port))

@[fun_prop] theorem feasible_inlD {o : Memory × α → FCode (Option CGraph.Port)} (ho : Feasible o) :
    Feasible fun x => inlD (o x) :=
  ho.fcode fun o => (⟨.inl o⟩ : FCode XLabel)

@[fun_prop] theorem feasible_mgD (hl : Feasible l) : Feasible fun x => mgD (l x) :=
  hl.fcode fun l => l.elim (fun _ => 0) Fin.val

@[fun_prop] theorem feasible_partnerLabelD (hl : Feasible l) :
    Feasible fun x => partnerLabelD (l x) :=
  hl.fcode fun l => (⟨l.elim .inl fun i => .inr (Margulis.partner i)⟩ : FCode XLabel)

@[fun_prop] theorem feasible_rotXD (hT : Feasible T) {z : Memory × α → ℕ} (hz : Feasible z)
    (hl : Feasible l) : Feasible fun x => rotXD (T x) (z x) (l x) := by
  unfold rotXD; fun_prop

@[fun_prop] theorem feasible_conXD (hT : Feasible T) {z : Memory × α → ℕ} (hz : Feasible z)
    (hl : Feasible l) : Feasible fun x => conXD (T x) (z x) (l x) := by
  unfold conXD; fun_prop

@[fun_prop] theorem feasible_stepD (hT : Feasible T)
    {acc : Memory × α → ℕ × List (FCode XLabel × FCode Con)} (hacc : Feasible acc)
    (hl : Feasible l) : Feasible fun x => stepD (T x) (acc x) (l x) := by
  unfold stepD; fun_prop

@[fun_prop] theorem feasible_traceD (hT : Feasible T) {z : Memory × α → ℕ} (hz : Feasible z)
    {ls : Memory × α → List (FCode XLabel)} (hls : Feasible ls) :
    Feasible fun x => traceD (T x) (z x) (ls x) := by
  unfold traceD
  refine Feasible.foldl (h := fun x => stepD (T x))
    (feasible_stepD hT.under (by fun_prop) (by fun_prop)) hls (by fun_prop)
    (fun x => 2 * (max (z x) (zBound (T x)) + 1) + ((ls x).length * (2 * pairBound + 2) + 1) + 1)
    (by fun_prop) fun x v hv => ?_
  obtain ⟨h₁, h₂⟩ := foldl_stepD_le (T x) v (z x) []
  rw [size_prod', size_nat]
  have h₃ := size_list_le (l := (v.foldl (stepD (T x)) (z x, [])).2) fun p _ => size_pair_le p
  have h₄ : v.length ≤ (ls x).length := hv.length_le
  rw [h₂, List.length_nil, zero_add] at h₃
  have h₅ : v.length * (2 * pairBound + 2) ≤ (ls x).length * (2 * pairBound + 2) :=
    Nat.mul_le_mul_right _ h₄
  generalize v.length * (2 * pairBound + 2) = a at *
  generalize (ls x).length * (2 * pairBound + 2) = b at *
  omega

@[fun_prop] theorem feasible_rlD {s : Memory × α → FCode Steps} (hs : Feasible s) :
    Feasible fun x => rlD (s x) :=
  hs.fcode fun s => (RCGraph.relevant gapT s).map FCode.mk

@[fun_prop] theorem feasible_powEdgeD (hT : Feasible T) {z : Memory × α → ℕ} (hz : Feasible z)
    {s : Memory × α → FCode Steps} (hs : Feasible s) :
    Feasible fun x => powEdgeD (T x) (z x) (s x) := by
  have htr : Feasible fun x => (traceD (T x) (z x) (rlD (s x))).2 := by fun_prop
  have hc := Feasible.bounded₂ hs htr powConD (Fintype.card Steps)
    ((2 * gapT + 1) * (2 * pairBound + 2) + 1) (fun x => FCode.size_le _) fun x => by
      refine (size_list_le fun p _ => size_pair_le p).trans ?_
      rw [length_traceD]
      have := Nat.mul_le_mul_right (2 * pairBound + 2) (length_rlD (s x))
      generalize (rlD (s x)).length * (2 * pairBound + 2) = a at *
      generalize (2 * gapT + 1) * (2 * pairBound + 2) = b at *
      omega
  unfold powEdgeD
  exact (by fun_prop : Feasible fun x => (traceD (T x) (z x) (rlD (s x))).1).pair hc

end Tab

end TrulyConcurrentDebate.PCPP
