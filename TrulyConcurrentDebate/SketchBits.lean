module

public import TrulyConcurrentDebate.BinaryCode
public import TrulyConcurrentDebate.Machine.Binary

/-!
# The sketch as algorithms on bits

The parts of the sketch of Lemma 4.1 and its decoder, as functions of lists of bits. A field
element is a word of `BitField.lean`, the label `ι(j)` of the paper's address `j + 1` is the word of
its bits, and the moduli `pF, pK` of `𝔽_{2^ℓ}` and `𝔽_{2^b}` are inputs. `BinarySketch.lean` proves
that these algorithms compute the sketch of `Sketch.lean`.

Everything the judge does with a sketch stays in binary: "for a comparison the judge scans the
coarse strings, checks the triples in (C.2) and computes the field powers by repeated squaring".
Counts and addresses are compared and incremented in binary, never written in unary.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

namespace SketchBits

variable (pF pK : List Bool)

/-! ### Seeds -/

/-- The first field element `A` of the map numbered `i`. A seed consists of `R` maps, each of two
field elements of `ℓ` bits, followed by the point `u` of the fingerprints. -/
def mapA (ℓ : ℕ) (v : List Bool) (i : ℕ) : List Bool := (v.drop (2 * ℓ * i)).take ℓ

/-- The second field element `B` of the map numbered `i`. -/
def mapB (ℓ : ℕ) (v : List Bool) (i : ℕ) : List Bool := (v.drop (2 * ℓ * i + ℓ)).take ℓ

/-- The point `u` of the fingerprints. -/
def point (ℓ R : ℕ) (v : List Bool) : List Bool := v.drop (2 * ℓ * R)

/-! ### Retained addresses -/

/-- "Take `ι(j)` to be the `ℓ`-bit representation of `j`", here of the paper's address `j + 1`. -/
def labelBits (ℓ j : ℕ) : List Bool := bits ℓ (j + 1)

/-- Whether the map `(A, B)` retains `j` at level `a`: the first `a` bits of `Aι(j) + B` vanish. -/
def retainsBits (A B : List Bool) (a j : ℕ) : Bool :=
  ((add (mul pF A (labelBits pF.length j)) B).take a).all (! ·)

/-- The addresses with bit one that the map retains at level `a`, in increasing order. -/
def retainedList (A B : List Bool) (a : ℕ) (x : List Bool) : List ℕ :=
  (List.range x.length).filter fun j => x.getD j false && retainsBits pF A B a j

/-- The sum of the labels of a list of addresses. -/
def labelSum (js : List ℕ) : List Bool :=
  js.foldr (fun j acc => add (labelBits pF.length j) acc) (zero pF.length)

/-- The fingerprint `∑ u^j` of a list of addresses. -/
def printSum (ℓ : ℕ) (u : List Bool) (js : List ℕ) : List Bool :=
  js.foldr (fun j acc => add (pow pK u (labelBits ℓ j)) acc) (zero pK.length)

/-! ### The coarse string and the fine blocks -/

/-- "For each map and level, include the parity of the retained ones in `C_v(x)`." -/
def coarseList (R : ℕ) (v x : List Bool) : List Bool :=
  (List.range R).flatMap fun i => (List.range pF.length).map fun a =>
    (retainedList pF (mapA pF.length v i) (mapB pF.length v i) (a + 1) x).length.testBit 0

/-- The triple of equation (C.2). "The three entries use, respectively, `⌈log(N+1)⌉, ℓ, b` bits."
-/
def triple (k : ℕ) (u : List Bool) (js : List ℕ) : List Bool :=
  bits k js.length ++ labelSum pF js ++ printSum pK pF.length u js

/-- The fine block at level `a`, from the first `R'` maps. -/
def fineList (R R' k : ℕ) (v : List Bool) (a : ℕ) (x : List Bool) : List Bool :=
  (List.range R').flatMap fun i => triple pF pK k (point pF.length R v)
    (retainedList pF (mapA pF.length v i) (mapB pF.length v i) (a + 1) x)

/-! ### The level -/

/-- "An eligible level is one at which the parities of the two words differ for at least `R/8`
maps." -/
def eligibleBits (R ℓ : ℕ) (c c' : List Bool) (a : ℕ) : Bool :=
  decide (R ≤ 8 * ((List.range R).filter fun i =>
    c.getD (i * ℓ + a) false != c'.getD (i * ℓ + a) false).length)

/-- "Take the largest eligible level, defaulting to level one." -/
def levelList (R ℓ : ℕ) (c c' : List Bool) : ℕ :=
  (List.range ℓ).foldl (fun acc a => if eligibleBits R ℓ c c' a then a else acc) 0

/-! ### The decoder -/

/-- The label part of a triple. -/
def labelPart (k : ℕ) (t : List Bool) : List Bool := (t.drop k).take pF.length

/-- The fingerprint part of a triple. -/
def printPart (k : ℕ) (t : List Bool) : List Bool := t.drop (k + pF.length)

/-- The sum of the two labels, the label of the address named by a pair of triples. -/
def pairLabel (k : ℕ) (t t' : List Bool) : List Bool := add (labelPart pF k t) (labelPart pF k t')

/-- The test on a pair of triples. "Require that the integer counts differ by one and that the XOR
of the two labels names a valid address `j`. Require also that the two field sums add to `u^j`."
The address is in `1, …, N`, compared in binary with the bits `Nb` of `N`. The result is the label
of the address and the two predicted bits, "the larger count identifies the word with bit one". -/
def readBits (k : ℕ) (Nb u t t' : List Bool) : Option (List Bool × Bool × Bool) :=
  bif (pairLabel pF k t t').any id && !ltBits Nb (pairLabel pF k t t') &&
      (succBits (t'.take k) == t.take k || succBits (t.take k) == t'.take k) &&
      add (printPart pF k t) (printPart pF k t') == pow pK u (pairLabel pF k t t')
  then some (pairLabel pF k t t', succBits (t'.take k) == t.take k,
    succBits (t.take k) == t'.take k)
  else none

/-- The triple of a fine block with the given number. -/
def block (k i : ℕ) (h : List Bool) : List Bool :=
  (h.drop (i * (k + pF.length + pK.length))).take (k + pF.length + pK.length)

/-- The decoder, "the first passing pair, with failure if there is none". -/
def decodeList (R' k : ℕ) (Nb u h h' : List Bool) : Option (List Bool × Bool × Bool) :=
  (List.range R').findSome? fun i => readBits pF pK k Nb u (block pF pK k i h) (block pF pK k i h')

end SketchBits

theorem findSome?_eq {β γ : Type} (l : List β) (f : β → Option γ) :
    l.findSome? f = ((l.map f).find? fun o => o.isSome).getD none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.map_cons, List.find?_cons]
    cases f a <;> simp [ih]

/-! ### Running time -/

namespace Machine.Feasible

open SketchBits

variable {α : Type} [Coded α] {pF pK A B v x u t t' c c' h h' Nb : Memory × α → List Bool}
  {ℓ R R' k a i j : Memory × α → ℕ} {js : Memory × α → List ℕ}

@[fun_prop]
theorem mapA (hℓ : Feasible ℓ) (hv : Feasible v) (hi : Feasible i) :
    Feasible fun x => SketchBits.mapA (ℓ x) (v x) (i x) := by
  unfold SketchBits.mapA
  fun_prop

@[fun_prop]
theorem mapB (hℓ : Feasible ℓ) (hv : Feasible v) (hi : Feasible i) :
    Feasible fun x => SketchBits.mapB (ℓ x) (v x) (i x) := by
  unfold SketchBits.mapB
  fun_prop

@[fun_prop]
theorem point (hℓ : Feasible ℓ) (hR : Feasible R) (hv : Feasible v) :
    Feasible fun x => SketchBits.point (ℓ x) (R x) (v x) := by
  unfold SketchBits.point
  fun_prop

@[fun_prop]
theorem labelBits (hℓ : Feasible ℓ) (hj : Feasible j) :
    Feasible fun x => SketchBits.labelBits (ℓ x) (j x) := by
  unfold SketchBits.labelBits
  fun_prop

@[fun_prop]
theorem retainsBits (hF : Feasible pF) (hA : Feasible A) (hB : Feasible B) (ha : Feasible a)
    (hj : Feasible j) :
    Feasible fun x => SketchBits.retainsBits (pF x) (A x) (B x) (a x) (j x) := by
  unfold SketchBits.retainsBits
  fun_prop

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem retainedList_base : Feasible fun y : Memory × ((List Bool × (List Bool × List Bool)) ×
    (ℕ × List Bool)) => SketchBits.retainedList y.2.1.1 y.2.1.2.1 y.2.1.2.2 y.2.2.1 y.2.2.2 := by
  unfold SketchBits.retainedList
  fun_prop

@[fun_prop]
theorem retainedList (hF : Feasible pF) (hA : Feasible A) (hB : Feasible B) (ha : Feasible a)
    (hx : Feasible x) :
    Feasible fun y => SketchBits.retainedList (pF y) (A y) (B y) (a y) (x y) := by
  have h := retainedList_base.comp ((hF.pair (hA.pair hB)).pair (ha.pair hx))
  exact h

theorem length_foldr_add_le (l : List ℕ) (g : ℕ → List Bool) (d : ℕ) :
    (l.foldr (fun j acc => BitField.add (g j) acc) (BitField.zero d)).length ≤ d := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons]
    simp only [BitField.add, List.length_zipWith]
    exact (min_le_right _ _).trans ih

theorem labelSum_base : Feasible fun y : Memory × (List Bool × List ℕ) =>
    SketchBits.labelSum y.2.1 y.2.2 := by
  unfold SketchBits.labelSum
  refine Feasible.foldr (h := fun (y : Memory × (List Bool × List ℕ)) (j : ℕ) (acc : List Bool) =>
    BitField.add (SketchBits.labelBits y.2.1.length j) acc) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun y => 4 * y.2.1.length + 1) (by fun_prop)
    fun y w _ => ?_
  rw [size_bits]
  have := length_foldr_add_le w (SketchBits.labelBits y.2.1.length) y.2.1.length
  omega

@[fun_prop]
theorem labelSum (hF : Feasible pF) (hjs : Feasible js) :
    Feasible fun x => SketchBits.labelSum (pF x) (js x) := by
  have h := labelSum_base.comp (hF.pair hjs)
  exact h

theorem printSum_base : Feasible fun y : Memory × ((List Bool × ℕ) × (List Bool × List ℕ)) =>
    SketchBits.printSum y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 := by
  unfold SketchBits.printSum
  refine Feasible.foldr (h := fun (y : Memory × ((List Bool × ℕ) × (List Bool × List ℕ))) (j : ℕ)
    (acc : List Bool) => BitField.add (BitField.pow y.2.1.1 y.2.2.1
    (SketchBits.labelBits y.2.1.2 j)) acc) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun y => 4 * y.2.1.1.length + 1) (by fun_prop) fun y w _ => ?_
  rw [size_bits]
  have := length_foldr_add_le w (fun j => BitField.pow y.2.1.1 y.2.2.1
    (SketchBits.labelBits y.2.1.2 j)) y.2.1.1.length
  omega

@[fun_prop]
theorem printSum (hK : Feasible pK) (hℓ : Feasible ℓ) (hu : Feasible u) (hjs : Feasible js) :
    Feasible fun x => SketchBits.printSum (pK x) (ℓ x) (u x) (js x) := by
  have h := printSum_base.comp ((hK.pair hℓ).pair (hu.pair hjs))
  exact h

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem coarseList_base : Feasible fun y : Memory × ((List Bool × ℕ) × (List Bool × List Bool)) =>
    SketchBits.coarseList y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 := by
  unfold SketchBits.coarseList
  fun_prop

@[fun_prop]
theorem coarseList (hF : Feasible pF) (hR : Feasible R) (hv : Feasible v) (hx : Feasible x) :
    Feasible fun y => SketchBits.coarseList (pF y) (R y) (v y) (x y) := by
  have h := coarseList_base.comp ((hF.pair hR).pair (hv.pair hx))
  exact h

@[fun_prop]
theorem triple (hF : Feasible pF) (hK : Feasible pK) (hk : Feasible k) (hu : Feasible u)
    (hjs : Feasible js) :
    Feasible fun x => SketchBits.triple (pF x) (pK x) (k x) (u x) (js x) := by
  unfold SketchBits.triple
  fun_prop

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem fineList_base : Feasible fun y : Memory × ((List Bool × List Bool) × ((ℕ × (ℕ × ℕ)) ×
    (List Bool × (ℕ × List Bool)))) =>
    SketchBits.fineList y.2.1.1 y.2.1.2 y.2.2.1.1 y.2.2.1.2.1 y.2.2.1.2.2 y.2.2.2.1 y.2.2.2.2.1
      y.2.2.2.2.2 := by
  unfold SketchBits.fineList
  fun_prop

@[fun_prop]
theorem fineList (hF : Feasible pF) (hK : Feasible pK) (hR : Feasible R) (hR' : Feasible R')
    (hk : Feasible k) (hv : Feasible v) (ha : Feasible a) (hx : Feasible x) :
    Feasible fun y => SketchBits.fineList (pF y) (pK y) (R y) (R' y) (k y) (v y) (a y) (x y) := by
  have h := fineList_base.comp ((hF.pair hK).pair ((hR.pair (hR'.pair hk)).pair
    (hv.pair (ha.pair hx))))
  exact h

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem eligibleBits_base : Feasible fun y : Memory × ((ℕ × ℕ) × (List Bool × (List Bool × ℕ))) =>
    SketchBits.eligibleBits y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2.1 y.2.2.2.2 := by
  unfold SketchBits.eligibleBits
  fun_prop

@[fun_prop]
theorem eligibleBits (hR : Feasible R) (hℓ : Feasible ℓ) (hc : Feasible c) (hc' : Feasible c')
    (ha : Feasible a) :
    Feasible fun x => SketchBits.eligibleBits (R x) (ℓ x) (c x) (c' x) (a x) := by
  have h := eligibleBits_base.comp ((hR.pair hℓ).pair (hc.pair (hc'.pair ha)))
  exact h

theorem foldl_last_le {P : ℕ → Bool} (w : List ℕ) (n acc : ℕ) (hacc : acc ≤ n)
    (hw : ∀ a ∈ w, a < n) : w.foldl (fun acc a => if P a then a else acc) acc ≤ n := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons a w ih =>
    refine ih _ ?_ fun b hb => hw b (List.mem_cons_of_mem a hb)
    dsimp only
    split
    · exact (hw a List.mem_cons_self).le
    · exact hacc

theorem levelList_base : Feasible fun y : Memory × ((ℕ × ℕ) × (List Bool × List Bool)) =>
    SketchBits.levelList y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 := by
  unfold SketchBits.levelList
  refine Feasible.foldl (h := fun (y : Memory × ((ℕ × ℕ) × (List Bool × List Bool))) (acc a : ℕ) =>
    if SketchBits.eligibleBits y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 a then a else acc) (by fun_prop)
    (by fun_prop) (.const 0) (fun y => y.2.1.2 + 1)
    (by fun_prop) fun y w hw => ?_
  rw [size_nat]
  have := foldl_last_le (P := SketchBits.eligibleBits y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2) w y.2.1.2
    0 (Nat.zero_le _) fun a ha => List.mem_range.mp (hw.subset ha)
  omega

@[fun_prop]
theorem levelList (hR : Feasible R) (hℓ : Feasible ℓ) (hc : Feasible c) (hc' : Feasible c') :
    Feasible fun x => SketchBits.levelList (R x) (ℓ x) (c x) (c' x) := by
  have h := levelList_base.comp ((hR.pair hℓ).pair (hc.pair hc'))
  exact h

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem readBits_base : Feasible fun y : Memory × ((List Bool × (List Bool × ℕ)) ×
    ((List Bool × List Bool) × (List Bool × List Bool))) =>
    SketchBits.readBits y.2.1.1 y.2.1.2.1 y.2.1.2.2 y.2.2.1.1 y.2.2.1.2 y.2.2.2.1 y.2.2.2.2 := by
  unfold SketchBits.readBits SketchBits.pairLabel SketchBits.labelPart SketchBits.printPart
  fun_prop

@[fun_prop]
theorem readBits (hF : Feasible pF) (hK : Feasible pK) (hk : Feasible k) (hN : Feasible Nb)
    (hu : Feasible u) (ht : Feasible t) (ht' : Feasible t') :
    Feasible fun x => SketchBits.readBits (pF x) (pK x) (k x) (Nb x) (u x) (t x) (t' x) := by
  have h := readBits_base.comp ((hF.pair (hK.pair hk)).pair ((hN.pair hu).pair (ht.pair ht')))
  exact h

@[fun_prop]
theorem block (hF : Feasible pF) (hK : Feasible pK) (hk : Feasible k) (hi : Feasible i)
    (hh : Feasible h) : Feasible fun x => SketchBits.block (pF x) (pK x) (k x) (i x) (h x) := by
  unfold SketchBits.block
  fun_prop

set_option maxHeartbeats 2000000 in
-- `fun_prop` works through the nested projections of many arguments.
theorem decodeList_base : Feasible fun y : Memory × ((List Bool × (List Bool × (ℕ × ℕ))) ×
    ((List Bool × List Bool) × (List Bool × List Bool))) =>
    SketchBits.decodeList y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 y.2.2.1.1 y.2.2.1.2 y.2.2.2.1
      y.2.2.2.2 := by
  unfold SketchBits.decodeList
  simp only [findSome?_eq]
  fun_prop

@[fun_prop]
theorem decodeList (hF : Feasible pF) (hK : Feasible pK) (hR' : Feasible R') (hk : Feasible k)
    (hN : Feasible Nb) (hu : Feasible u) (hh : Feasible h) (hh' : Feasible h') :
    Feasible fun x =>
      SketchBits.decodeList (pF x) (pK x) (R' x) (k x) (Nb x) (u x) (h x) (h' x) := by
  have h := decodeList_base.comp ((hF.pair (hK.pair (hR'.pair hk))).pair
    ((hN.pair hu).pair (hh.pair hh')))
  exact h

end Machine.Feasible

end TrulyConcurrentDebate
