module

public import TrulyConcurrentDebate.SketchBits
public import TrulyConcurrentDebate.SimpleSketch
public import TrulyConcurrentDebate.CitedPCPP

/-!
# The sketch computed on bits

The algorithms of `SketchBits.lean` compute the sketch of Lemma 4.1. A seed of `2ℓR + b` bits
writes `R` maps and a point in the fields `𝔽_{2^ℓ} = 𝔽₂[X]/(X^ℓ + pF)` and
`𝔽_{2^b} = 𝔽₂[X]/(X^b + pK)`, the coarse string and the fine blocks are the bits that
`SimpleSketch.lean` writes, and the level and the decoder agree with those of `Sketch.lean`. The
moduli come from the search of `BitField.lean`, and the parameters are computable from `N`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-! ### Lists of blocks -/

theorem length_flatMap_range {β : Type} {f : ℕ → List β} {c : ℕ} (hf : ∀ i, (f i).length = c)
    (R : ℕ) : ((List.range R).flatMap f).length = R * c := by
  simp [List.length_flatMap, hf]

/-- A list of blocks of fixed length `c` has the block numbered `i` at `i·c`. -/
theorem take_drop_flatMap {β : Type} {f : ℕ → List β} {c : ℕ} (hf : ∀ i, (f i).length = c) :
    ∀ {R i : ℕ}, i < R → (((List.range R).flatMap f).drop (i * c)).take c = f i
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | R + 1, i, h => by
    have hlen := length_flatMap_range hf R
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hi | rfl
    · have hle : (i + 1) * c ≤ R * c := Nat.mul_le_mul_right c hi
      rw [Nat.succ_mul] at hle
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega), take_drop_flatMap hf hi]
    · rw [List.drop_left' hlen, List.take_of_length_le (hf i).le]

theorem getD_flatMap {f : ℕ → List Bool} {c : ℕ} (hf : ∀ i, (f i).length = c) {R i a : ℕ}
    (hi : i < R) (ha : a < c) :
    ((List.range R).flatMap f).getD (i * c + a) false = (f i).getD a false := by
  rw [← take_drop_flatMap hf hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true ha), List.getElem?_drop]

/-- A list is the concatenation of its blocks of length `c` and the rest. -/
theorem flatMap_take_drop {β : Type} (L : List β) (c : ℕ) :
    ∀ R : ℕ, ((List.range R).flatMap fun i => (L.drop (c * i)).take c) ++ L.drop (c * R) = L
  | 0 => by simp
  | R + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, Nat.mul_succ, ← List.drop_drop, List.take_append_drop]
    exact flatMap_take_drop L c R

theorem findSome?_bind {β γ δ : Type} (l : List β) (f : β → Option γ) (g : γ → Option δ)
    (h : ∀ a o, f a = some o → (g o).isSome) :
    (l.findSome? f).bind g = l.findSome? fun a => (f a).bind g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons]
    cases hfa : f a with
    | none => simpa using ih
    | some o =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (h a o hfa)
      simp [hd]

/-- The first passing index in `Fin R'` is the first passing number below `R'`. -/
theorem findSome?_finRange {γ : Type} (R' : ℕ) (f : ℕ → Option γ) :
    (List.range R').findSome? f = (List.finRange R').findSome? fun i => f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.findSome?_map]
  rfl

theorem length_filter_range {R : ℕ} (p : ℕ → Bool) (q : Fin R → Prop) [DecidablePred q]
    (h : ∀ i : Fin R, p i.val = decide (q i)) :
    ((List.range R).filter p).length = (Finset.univ.filter q).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange R).filter _)]
  congr 1
  ext i
  simp [h]

/-- The members of a finite set of addresses, in increasing order. -/
theorem sum_filter_finRange {M : Type*} [AddCommMonoid M] {N : ℕ} (q : Fin N → Prop)
    [DecidablePred q] (g : Fin N → M) :
    (((List.finRange N).filter fun j => decide (q j)).map g).sum =
      ∑ j ∈ Finset.univ.filter q, g j := by
  rw [← List.sum_toFinset g ((List.nodup_finRange N).filter _)]
  congr 1
  ext j
  simp

theorem length_filter_finRange {N : ℕ} (q : Fin N → Prop) [DecidablePred q] :
    ((List.finRange N).filter fun j => decide (q j)).length = (Finset.univ.filter q).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1
  ext j
  simp

/-! ### Numbers in binary -/

theorem any_id_eq (w : List Bool) : w.any id = decide (value w ≠ 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.any_cons, ih, value]
    cases a <;> simp

theorem getD_bits (d n i : ℕ) (hi : i < d) : (bits d n).getD i false = n.testBit i := by
  rw [List.getD_eq_getElem _ _ (by rw [length_bits]; exact hi), getElem_bits]

theorem ofFn_testBit (k n : ℕ) : List.ofFn (fun i : Fin k => n.testBit i) = bits k n := by
  rw [List.ofFn_eq_map, bits, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- A word names one of the addresses `1, …, N` exactly when it is the label of one. -/
theorem any_and_not_ltBits {N ℓ : ℕ} (hN : N < 2 ^ ℓ) {w : List Bool} (hw : w.length = ℓ) :
    (w.any id && !ltBits (bits ℓ N) w) = true ↔ ∃ j : Fin N, w = SketchBits.labelBits ℓ j.val := by
  have hval := value_lt_two_pow w
  rw [hw] at hval
  rw [any_id_eq, ltBits_eq (by rw [length_bits, hw]), value_bits hN, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨value w - 1, by omega⟩, ?_⟩
    rw [SketchBits.labelBits, Nat.sub_add_cancel (by omega), ← hw, bits_value]
  · rintro ⟨j, rfl⟩
    rw [SketchBits.labelBits, value_bits (by omega)]
    omega

theorem value_labelBits {N ℓ : ℕ} (hN : N < 2 ^ ℓ) (j : Fin N) :
    value (SketchBits.labelBits ℓ j.val) = j.val + 1 :=
  value_bits (by omega)

@[simp] theorem length_labelBits (ℓ j : ℕ) : (SketchBits.labelBits ℓ j).length = ℓ :=
  length_bits _ _

/-! ### Residues as fields -/

instance (p : List Bool) : Finite (Residue p) := Finite.of_equiv _ (coords p).toEquiv.symm

theorem charP_residue (p : List Bool) [Fact (Irreducible (poly p))] : CharP (Residue p) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (Residue p)).injective 2

/-- The word of the coordinates of a residue. -/
noncomputable def wordOf {p : List Bool} {c : ℕ} (h : p.length = c) (a : Residue p) : List Bool :=
  List.ofFn fun i => decide (coordsOf h a i = 1)

@[simp] theorem length_wordOf {p : List Bool} {c : ℕ} (h : p.length = c) (a : Residue p) :
    (wordOf h a).length = p.length := by
  rw [wordOf, List.length_ofFn, h]

@[simp] theorem residue_wordOf {p : List Bool} {c : ℕ} (h : p.length = c) (a : Residue p) :
    residue p (wordOf h a) = a := by
  subst h
  exact residue_word a

theorem toF₂_eq_zero {c : Bool} : toF₂ c = 0 ↔ c = false := by cases c <;> decide

/-! ### Labels, retained addresses and triples -/

section Parts

variable {pF pK : List Bool}

theorem label_coordsOf [Fact (Irreducible (poly pF))] {N ℓ : ℕ} (hF : pF.length = ℓ)
    (j : Fin N) :
    label (coordsOf hF).toAddEquiv j = residue pF (SketchBits.labelBits ℓ j.val) := by
  refine (coordsOf hF).injective (funext fun i => ?_)
  rw [coordsOf_residue hF (length_labelBits ℓ j.val)]
  change (coordsOf hF).toAddEquiv ((coordsOf hF).toAddEquiv.symm _) i = _
  rw [AddEquiv.apply_symm_apply]
  simp only [SketchBits.labelBits, getElem_bits, toF₂]

theorem retainsBits_iff [Fact (Irreducible (poly pF))] {N ℓ : ℕ} (hF : pF.length = ℓ) (hp : 1 ≤ ℓ)
    {A B : List Bool}
    (hA : A.length = ℓ) (hB : B.length = ℓ) (a : ℕ) (j : Fin N) :
    SketchBits.retainsBits pF A B a j.val = true ↔
      Retains (coordsOf hF).toAddEquiv (residue pF A, residue pF B) a j := by
  subst hF
  have hL := length_labelBits pF.length j.val
  have hm := length_mul hp hL (u := A)
  set W := add (mul pF A (SketchBits.labelBits pF.length j.val)) B with hW
  have hlen : W.length = pF.length := length_add hm hB
  have hres : residue pF A * label (coordsOf (rfl : pF.length = pF.length)).toAddEquiv j +
      residue pF B = residue pF W := by
    rw [label_coordsOf, hW, residue_add (hm.trans hB.symm), residue_mul hp _ hL]
  change (W.take a).all (! ·) = true ↔ ∀ i : Fin pF.length, i.val < a →
    (coordsOf rfl) (residue pF A * label (coordsOf rfl).toAddEquiv j + residue pF B) i = 0
  rw [hres, List.all_eq_true]
  constructor
  · intro h i hi
    rw [coordsOf_residue rfl hlen, toF₂_eq_zero]
    have := h W[i.val] (List.mem_iff_getElem.mpr ⟨i.val, by rw [List.length_take]; omega,
      List.getElem_take⟩)
    simpa using this
  · intro h y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_take] at hi
    have := h ⟨i, by omega⟩ (by simp only; omega)
    rw [coordsOf_residue rfl hlen, toF₂_eq_zero] at this
    rw [List.getElem_take]
    simp only at this
    simp [this]

/-- The retained ones are listed in increasing order. -/
theorem retainedList_eq [Fact (Irreducible (poly pF))] {N ℓ : ℕ} (hF : pF.length = ℓ) (hp : 1 ≤ ℓ)
    {A B : List Bool}
    (hA : A.length = ℓ) (hB : B.length = ℓ) (a : ℕ) (x : Word N) :
    SketchBits.retainedList pF A B a x.list = ((List.finRange N).filter fun j =>
      decide (j ∈ retained (coordsOf hF).toAddEquiv (residue pF A, residue pF B) a (ones x))).map
        Fin.val := by
  rw [SketchBits.retainedList, Word.length_list, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [Function.comp_apply, Word.getD_list, Bool.eq_iff_iff, Bool.and_eq_true,
    retainsBits_iff hF hp hA hB, decide_eq_true_iff, mem_retained, ones, Finset.mem_filter]
  simp

theorem length_retainedList [Fact (Irreducible (poly pF))] {N ℓ : ℕ} (hF : pF.length = ℓ)
    (hp : 1 ≤ ℓ) {A B : List Bool} (hA : A.length = ℓ) (hB : B.length = ℓ) (a : ℕ) (x : Word N) :
    (SketchBits.retainedList pF A B a x.list).length =
      (retained (coordsOf hF).toAddEquiv (residue pF A, residue pF B) a (ones x)).card := by
  rw [retainedList_eq hF hp hA hB, List.length_map, length_filter_finRange]
  congr 1
  ext j
  simp

theorem length_labelSum (js : List ℕ) : (SketchBits.labelSum pF js).length = pF.length := by
  induction js with
  | nil => exact length_zero _
  | cons j js ih => exact length_add (length_labelBits _ _) ih

theorem residue_labelSum (js : List ℕ) : residue pF (SketchBits.labelSum pF js) =
    (js.map fun j => residue pF (SketchBits.labelBits pF.length j)).sum := by
  induction js with
  | nil => exact residue_zero _
  | cons j js ih =>
    change residue pF (add (SketchBits.labelBits pF.length j) (SketchBits.labelSum pF js)) = _
    rw [residue_add ((length_labelBits _ _).trans (length_labelSum js).symm), ih, List.map_cons,
      List.sum_cons]

theorem length_printSum (hp : 1 ≤ pK.length) {u : List Bool} (hu : u.length = pK.length)
    (ℓ : ℕ) (js : List ℕ) : (SketchBits.printSum pK ℓ u js).length = pK.length := by
  induction js with
  | nil => exact length_zero _
  | cons j js ih => exact length_add (length_pow hp hu) ih

theorem residue_printSum (hp : 1 ≤ pK.length) {u : List Bool} (hu : u.length = pK.length)
    (ℓ : ℕ) (js : List ℕ) : residue pK (SketchBits.printSum pK ℓ u js) =
      (js.map fun j => residue pK u ^ value (SketchBits.labelBits ℓ j)).sum := by
  induction js with
  | nil => exact residue_zero _
  | cons j js ih =>
    change residue pK (add (pow pK u (SketchBits.labelBits ℓ j)) (SketchBits.printSum pK ℓ u js)) =
      _
    rw [residue_add ((length_pow hp hu).trans (length_printSum hp hu ℓ js).symm),
      residue_pow hp hu, ih, List.map_cons, List.sum_cons]

theorem length_triple (hp : 1 ≤ pK.length) {u : List Bool} (hu : u.length = pK.length)
    (k : ℕ) (js : List ℕ) :
    (SketchBits.triple pF pK k u js).length = k + pF.length + pK.length := by
  rw [SketchBits.triple, List.length_append, List.length_append, length_bits, length_labelSum,
    length_printSum hp hu]

theorem list_tripleBits {F K : Type} [Field F] [Field K] {N ℓ b : ℕ}
    (e : F ≃+ (Fin ℓ → ZMod 2)) (e' : K ≃+ (Fin b → ZMod 2)) (k : ℕ)
    (t : Fin (N + 1) × F × K) : Word.list (tripleBits e e' k t) = bits k t.1.val ++
      List.ofFn (fun i => decide (e t.2.1 i = 1)) ++
        List.ofFn (fun i => decide (e' t.2.2 i = 1)) := by
  change List.ofFn (Fin.append (Fin.append _ _) _) = _
  rw [List.ofFn_fin_append, List.ofFn_fin_append, ofFn_testBit]

theorem list_tripleBits_coordsOf {N ℓ b : ℕ} (hF : pF.length = ℓ) (hK : pK.length = b)
    [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))] (k : ℕ)
    (t : Fin (N + 1) × Residue pF × Residue pK) :
    Word.list (tripleBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv k t) =
      bits k t.1.val ++ wordOf hF t.2.1 ++ wordOf hK t.2.2 :=
  list_tripleBits _ _ k t

/-- The bits of the triple of a set of retained addresses. -/
theorem triple_retained {N ℓ b : ℕ} (hF : pF.length = ℓ) (hK : pK.length = b)
    [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))] (hb : 1 ≤ b) (hN : N < 2 ^ ℓ)
    (k : ℕ) {u : List Bool} (hu : u.length = b) (I : Finset (Fin N)) :
    SketchBits.triple pF pK k u (((List.finRange N).filter fun j => decide (j ∈ I)).map Fin.val) =
      (tripleBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv k
        (triple (coordsOf hF).toAddEquiv (residue pK u) I)).list := by
  subst hF hK
  have hmem : Finset.univ.filter (fun j => j ∈ I) = I := by
    ext j
    simp
  rw [list_tripleBits_coordsOf, SketchBits.triple]
  congr 1
  · congr 1
    · rw [List.length_map, length_filter_finRange, hmem]
      rfl
    · refine residue_injOn (length_labelSum _) (length_wordOf _ _) ?_
      rw [residue_wordOf, residue_labelSum, List.map_map, Function.comp_def,
        sum_filter_finRange, hmem]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [label_coordsOf]
  · refine residue_injOn (length_printSum hb hu _ _) (length_wordOf _ _) ?_
    rw [residue_wordOf, residue_printSum hb hu, List.map_map, Function.comp_def,
      sum_filter_finRange, hmem]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [value_labelBits hN]

/-! ### Reading a pair of triples -/

/-- The address named by a label. The paper's `j + 1` is written in the label of `j`. -/
def toAddress (N : ℕ) (o : List Bool × Bool × Bool) : Option (Fin N × Bool × Bool) :=
  if h : value o.1 - 1 < N then some (⟨value o.1 - 1, h⟩, o.2) else none

theorem toAddress_labelBits {N ℓ : ℕ} (hN : N < 2 ^ ℓ) (j : Fin N) (c : Bool × Bool) :
    toAddress N (SketchBits.labelBits ℓ j.val, c) = some (j, c) := by
  have hv : value (SketchBits.labelBits ℓ j.val) - 1 = j.val := by
    rw [value_labelBits hN]
    rfl
  rw [toAddress, dite_eq_left (by simp only; rw [hv]; exact j.isLt)]
  exact congrArg some (Prod.ext (Fin.ext hv) rfl)

theorem parts_append {k : ℕ} {A B C : List Bool} (hA : A.length = k) (hB : B.length = pF.length) :
    (A ++ B ++ C).take k = A ∧ SketchBits.labelPart pF k (A ++ B ++ C) = B ∧
      SketchBits.printPart pF k (A ++ B ++ C) = C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hA]
  · rw [SketchBits.labelPart, List.append_assoc, List.drop_left' hA, List.take_left' hB]
  · rw [SketchBits.printPart, List.append_assoc, ← List.drop_drop, List.drop_left' hA,
      List.drop_left' hB]

theorem succBits_bits_beq {k n n' : ℕ} (hn : n < 2 ^ k) (hn' : n' < 2 ^ k) :
    (succBits (bits k n') == bits k n) = decide (n = n' + 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
    succBits_eq_iff (by rw [length_bits, length_bits]), value_bits hn, value_bits hn']

theorem add_beq_pow (hp : 1 ≤ pK.length) {P P' u w : List Bool} (hP : P.length = pK.length)
    (hP' : P'.length = pK.length) (hu : u.length = pK.length) :
    (add P P' == pow pK u w) =
      decide (residue pK P + residue pK P' = residue pK u ^ value w) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← residue_add (hP.trans hP'.symm),
    ← residue_pow hp hu]
  exact ⟨congrArg _, residue_injOn (length_add hP hP') (length_pow hp hu)⟩

/-- A passing pair of triples names one of the addresses. -/
theorem isSome_toAddress_of_readBits {N k : ℕ} (hN : N < 2 ^ pF.length) {u T T' : List Bool}
    {o : List Bool × Bool × Bool} (hT : (SketchBits.labelPart pF k T).length = pF.length)
    (hT' : (SketchBits.labelPart pF k T').length = pF.length)
    (h : SketchBits.readBits pF pK k (bits pF.length N) u T T' = some o) :
    (toAddress N o).isSome := by
  rw [SketchBits.readBits, Bool.cond_eq_ite] at h
  split_ifs at h with hc
  obtain rfl := (Option.some_injective _ h).symm
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨j, hj⟩ := (any_and_not_ltBits hN (length_add hT hT')).mp hc.1.1
  rw [SketchBits.pairLabel, hj, toAddress_labelBits hN]
  rfl

/-- The decoder on bits reads a pair of triples as the decoder of `Sketch.lean` does. -/
theorem readBits_tripleBits {N ℓ b k : ℕ} (hF : pF.length = ℓ) (hK : pK.length = b)
    [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))] (hb : 1 ≤ b) (hN : N < 2 ^ ℓ)
    (hk : N + 1 ≤ 2 ^ k) {u : List Bool} (hu : u.length = b)
    (t t' : Fin (N + 1) × Residue pF × Residue pK) :
    (SketchBits.readBits pF pK k (bits ℓ N) u
      (Word.list (tripleBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv k t))
      (Word.list (tripleBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv k t'))).bind
        (toAddress N) = readPair (coordsOf hF).toAddEquiv (residue pK u) t t' := by
  subst hF hK
  rw [list_tripleBits_coordsOf, list_tripleBits_coordsOf]
  obtain ⟨hA, hB, hC⟩ := parts_append (pF := pF) (C := wordOf rfl t.2.2)
    (length_bits k t.1.val) (length_wordOf rfl t.2.1)
  obtain ⟨hA', hB', hC'⟩ := parts_append (pF := pF) (C := wordOf rfl t'.2.2)
    (length_bits k t'.1.val) (length_wordOf rfl t'.2.1)
  have ht := lt_of_lt_of_le t.1.isLt hk
  have ht' := lt_of_lt_of_le t'.1.isLt hk
  rw [SketchBits.readBits, SketchBits.pairLabel, hA, hB, hC, hA', hB', hC',
    succBits_bits_beq ht ht', succBits_bits_beq ht' ht,
    add_beq_pow hb (length_wordOf _ _) (length_wordOf _ _) hu, residue_wordOf, residue_wordOf]
  have hw : (add (wordOf rfl t.2.1) (wordOf rfl t'.2.1)).length = pF.length :=
    length_add (length_wordOf _ _) (length_wordOf _ _)
  have hres : residue pF (add (wordOf rfl t.2.1) (wordOf rfl t'.2.1)) = t.2.1 + t'.2.1 := by
    rw [residue_add ((length_wordOf _ _).trans (length_wordOf _ _).symm), residue_wordOf,
      residue_wordOf]
  generalize add (wordOf rfl t.2.1) (wordOf rfl t'.2.1) = w at hw hres
  by_cases hj : ∃ j : Fin N, w = SketchBits.labelBits pF.length j.val
  · obtain ⟨j, rfl⟩ := hj
    have hinv : Function.partialInv (label (coordsOf rfl).toAddEquiv) (t.2.1 + t'.2.1) = some j :=
      ((label_injective _ hN).isPartialInv j _).mpr (by rw [label_coordsOf, hres])
    rw [(any_and_not_ltBits hN hw).mpr ⟨j, rfl⟩, readPair, hinv, Option.bind_some,
      value_labelBits hN, Bool.true_and, Bool.cond_eq_ite]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff]
    by_cases hc : (t.1.val = t'.1.val + 1 ∨ t'.1.val = t.1.val + 1) ∧
        t.2.2 + t'.2.2 = residue pK u ^ (j.val + 1)
    · rw [ite_eq_left hc, ite_eq_left hc, Option.bind_some, toAddress_labelBits hN]
      obtain ⟨h₁, -⟩ := hc
      refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        exact decide_eq_decide.mpr (by omega)
    · rw [ite_eq_right hc, ite_eq_right hc]
      rfl
  · have hinv : Function.partialInv (label (N := N) (coordsOf rfl).toAddEquiv)
        (t.2.1 + t'.2.1) = none := by
      cases h : Function.partialInv (label (N := N) (coordsOf rfl).toAddEquiv)
        (t.2.1 + t'.2.1) with
      | none => rfl
      | some j =>
        have := ((label_injective _ hN).isPartialInv j _).mp h
        rw [label_coordsOf, ← hres] at this
        exact absurd ⟨j, (residue_injOn (length_labelBits _ _) hw this).symm⟩ hj
    have hfirst : (w.any id && !ltBits (bits pF.length N) w) = false :=
      Bool.eq_false_iff.mpr fun h => hj ((any_and_not_ltBits hN hw).mp h)
    rw [hfirst, readPair, hinv]
    rfl

end Parts

/-! ### The level -/

theorem foldl_last_spec (P : ℕ → Bool) (d : ℕ) : ∀ n : ℕ,
    ((List.range n).foldl (fun acc a => if P a then a else acc) d = d ∧ ∀ a < n, P a = false) ∨
      ((List.range n).foldl (fun acc a => if P a then a else acc) d < n ∧
        P ((List.range n).foldl (fun acc a => if P a then a else acc) d) = true ∧
          ∀ a < n, P a = true → a ≤ (List.range n).foldl (fun acc a => if P a then a else acc) d)
  | 0 => .inl ⟨rfl, fun a h => absurd h (Nat.not_lt_zero a)⟩
  | n + 1 => by
    have ih := foldl_last_spec P d n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun acc a => if P a then a else acc) d = r at ih ⊢
    cases hn : P n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
      · refine .inl ⟨h₁, fun a ha => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
        exacts [h₂ a ha, hn]
      · refine .inr ⟨by omega, h₂, fun a ha hPa => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
        · exact h₃ a ha hPa
        · rw [hn] at hPa
          cases hPa
    · simp only [↓reduceIte]
      exact .inr ⟨by omega, hn, fun a ha _ => by omega⟩

theorem levelList_lt {R ℓ : ℕ} (hℓ : 0 < ℓ) (c c' : List Bool) :
    SketchBits.levelList R ℓ c c' < ℓ := by
  rcases foldl_last_spec (SketchBits.eligibleBits R ℓ c c') 0 ℓ with ⟨h, -⟩ | ⟨h, -⟩
  · rw [SketchBits.levelList, h]
    exact hℓ
  · exact h

theorem getD_list_coarseBits {R ℓ : ℕ} (s : Fin R → Fin ℓ → Bool) (i : Fin R) (a : Fin ℓ) :
    (Word.list (coarseBits R ℓ s)).getD (i.val * ℓ + a.val) false = s i a := by
  rw [show i.val * ℓ + a.val = (finProdFinEquiv (i, a)).val by
    rw [finProdFinEquiv_apply_val]; ring, Word.getD_list, coarseBits_apply]

theorem eligibleBits_coarseBits {R ℓ : ℕ} (s s' : Fin R → Fin ℓ → Bool) (a : Fin ℓ) :
    SketchBits.eligibleBits R ℓ (Word.list (coarseBits R ℓ s)) (Word.list (coarseBits R ℓ s'))
      a.val = true ↔ Eligible s s' a := by
  rw [SketchBits.eligibleBits, decide_eq_true_iff]
  unfold Eligible
  rw [length_filter_range _ (fun i => s i a ≠ s' i a)]
  intro i
  rw [getD_list_coarseBits, getD_list_coarseBits]
  cases s i a <;> cases s' i a <;> rfl

theorem levelList_coarseBits {R ℓ : ℕ} [NeZero ℓ] (s s' : Fin R → Fin ℓ → Bool) :
    SketchBits.levelList R ℓ (Word.list (coarseBits R ℓ s)) (Word.list (coarseBits R ℓ s')) =
      (selectLevel s s').val := by
  classical
  rcases foldl_last_spec (SketchBits.eligibleBits R ℓ (Word.list (coarseBits R ℓ s))
    (Word.list (coarseBits R ℓ s'))) 0 ℓ with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · have hne : ¬ (Finset.univ.filter (Eligible s s')).Nonempty := by
      rintro ⟨a, ha⟩
      have := (eligibleBits_coarseBits s s' a).mpr (Finset.mem_filter.mp ha).2
      rw [h₂ a.val a.isLt] at this
      cases this
    rw [SketchBits.levelList, h₁, selectLevel, dite_eq_right hne]
    rfl
  · rw [SketchBits.levelList]
    have hel : Eligible s s' ⟨_, h₁⟩ := (eligibleBits_coarseBits s s' ⟨_, h₁⟩).mp h₂
    obtain ⟨hle, hsel⟩ := eligible_selectLevel hel
    exact le_antisymm hle
      (h₃ _ (selectLevel s s').isLt ((eligibleBits_coarseBits s s' _).mpr hsel))

/-! ### The sketch -/

/-- A list of bits as a word of fixed length. -/
def Word.ofList {n : ℕ} (l : List Bool) : Word n := fun i => l.getD i false

theorem Word.getD_ofList {n : ℕ} (l : List Bool) (i : Fin n) :
    (Word.ofList l : Word n) i = l.getD i false := rfl

theorem Word.list_ofList {n : ℕ} {l : List Bool} (h : l.length = n) :
    Word.list (Word.ofList l : Word n) = l := by
  subst h
  refine List.ext_getElem (Word.length_list _) fun i h₁ h₂ => ?_
  simp only [Word.list, Word.ofList, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h₂]

/-- **The sketch of Lemma 4.1 on bits.** A seed writes `R` maps and the point of the fingerprints,
with field elements of `ℓ` and `b` bits modulo `X^ℓ + pF` and `X^b + pK`. The coarse string has the
parities of one map after those of another, and a fine block has one triple after another. -/
def binarySketch (N ℓ b R R' k : ℕ) [NeZero ℓ] (pF pK : List Bool) :
    Sketch N ℓ (Word (2 * ℓ * R + b)) (Word (R * ℓ)) (Word (R' * (k + ℓ + b))) where
  coarse v x := Word.ofList (SketchBits.coarseList pF R v.list x.list)
  fine v a x := Word.ofList (SketchBits.fineList pF pK R R' k v.list a.val x.list)
  level c c' := ⟨SketchBits.levelList R ℓ c.list c'.list, levelList_lt (NeZero.pos ℓ) _ _⟩
  decode v h h' := (SketchBits.decodeList pF pK R' k (bits ℓ N)
    (SketchBits.point pF.length R v.list) h.list h'.list).bind (toAddress N)

/-- The seed of `Sketch.lean` that a seed on bits writes. -/
noncomputable def seedOf (R : ℕ) (pF pK v : List Bool) :
    (Fin R → Residue pF × Residue pF) × Residue pK :=
  (fun i => (residue pF (SketchBits.mapA pF.length v i),
    residue pF (SketchBits.mapB pF.length v i)),
    residue pK (SketchBits.point pF.length R v))

section Agreement

variable {N ℓ b R R' k : ℕ} {pF pK : List Bool}

theorem length_mapA {L : List Bool} (hL : L.length = 2 * ℓ * R + b) {i : ℕ} (hi : i < R) :
    (SketchBits.mapA ℓ L i).length = ℓ := by
  have h := Nat.mul_le_mul_left (2 * ℓ) hi
  rw [Nat.mul_succ] at h
  rw [SketchBits.mapA, List.length_take, List.length_drop, hL]
  omega

theorem length_mapB {L : List Bool} (hL : L.length = 2 * ℓ * R + b) {i : ℕ} (hi : i < R) :
    (SketchBits.mapB ℓ L i).length = ℓ := by
  have h := Nat.mul_le_mul_left (2 * ℓ) hi
  rw [Nat.mul_succ] at h
  rw [SketchBits.mapB, List.length_take, List.length_drop, hL]
  omega

theorem length_point {L : List Bool} (hL : L.length = 2 * ℓ * R + b) :
    (SketchBits.point ℓ R L).length = b := by
  rw [SketchBits.point, List.length_drop, hL]
  omega

variable [NeZero ℓ] [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))]

omit [Fact (Irreducible (poly pK))] in
theorem coarse_binarySketch (hF : pF.length = ℓ) (v : Word (2 * ℓ * R + b)) (x : Word N) :
    (binarySketch N ℓ b R R' k pF pK).coarse v x =
      coarseBits R ℓ (parities (coordsOf hF).toAddEquiv (seedOf R pF pK v.list).1 x) := by
  subst hF
  have hp : 1 ≤ pF.length := NeZero.one_le
  funext w
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective w
  rw [coarseBits_apply]
  change (SketchBits.coarseList pF R v.list x.list).getD (finProdFinEquiv (i, a)).val false = _
  rw [finProdFinEquiv_apply_val, show a.val + pF.length * i.val = i.val * pF.length + a.val by ring,
    SketchBits.coarseList, getD_flatMap (fun i => by simp) i.isLt a.isLt,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    length_retainedList rfl hp (length_mapA (Word.length_list v) i.isLt)
      (length_mapB (Word.length_list v) i.isLt), Nat.testBit_zero]
  exact decide_eq_decide.mpr Nat.odd_iff.symm

theorem fine_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (hN : N < 2 ^ ℓ) (hk : N + 1 ≤ 2 ^ k) (hR : R' ≤ R) (v : Word (2 * ℓ * R + b)) (a : Fin ℓ)
    (x : Word N) : (binarySketch N ℓ b R R' k pF pK).fine v a x =
      fineBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv hk R'
        ((sketch (coordsOf hF).toAddEquiv N hR).fine (seedOf R pF pK v.list) a x) := by
  subst hF hK
  have hp : 1 ≤ pF.length := NeZero.one_le
  have hu := length_point (Word.length_list v)
  funext w
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective w
  rw [fineBits_apply]
  change (SketchBits.fineList pF pK R R' k v.list a.val x.list).getD
    (finProdFinEquiv (i, s)).val false = _
  rw [finProdFinEquiv_apply_val, show s.val + (k + pF.length + pK.length) * i.val =
      i.val * (k + pF.length + pK.length) + s.val by ring, SketchBits.fineList,
    getD_flatMap (fun i => length_triple hb hu _ _) i.isLt s.isLt,
    retainedList_eq rfl hp (length_mapA (Word.length_list v) (lt_of_lt_of_le i.isLt hR))
      (length_mapB (Word.length_list v) (lt_of_lt_of_le i.isLt hR)),
    triple_retained rfl rfl hb hN k hu, Word.getD_list]
  rfl

omit [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))] in
theorem level_binarySketch (s s' : Fin R → Fin ℓ → Bool) :
    (binarySketch N ℓ b R R' k pF pK).level (coarseBits R ℓ s) (coarseBits R ℓ s') =
      selectLevel s s' :=
  Fin.ext (levelList_coarseBits s s')

theorem take_drop_list {R' c : ℕ} (W : Word (R' * c)) (i : Fin R') :
    (W.list.drop (i.val * c)).take c = List.ofFn fun s : Fin c => W (finProdFinEquiv (i, s)) := by
  have h := Nat.mul_le_mul_right c i.isLt
  rw [Nat.succ_mul] at h
  refine List.ext_getElem ?_ fun s h₁ h₂ => ?_
  · rw [List.length_take, List.length_drop, Word.length_list, List.length_ofFn]
    omega
  · rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    simp only [Word.list, List.getElem_ofFn]
    congr 1
    ext
    rw [finProdFinEquiv_apply_val]
    simp only
    ring

theorem decode_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (hN : N < 2 ^ ℓ) (hk : N + 1 ≤ 2 ^ k) (hR : R' ≤ R) (v : Word (2 * ℓ * R + b))
    (t t' : Fin R' → Fin (N + 1) × Residue pF × Residue pK) :
    (binarySketch N ℓ b R R' k pF pK).decode v
      (fineBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv hk R' t)
      (fineBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv hk R' t') =
        (sketch (coordsOf hF).toAddEquiv N hR).decode (seedOf R pF pK v.list) t t' := by
  subst hF hK
  have hu := length_point (Word.length_list v)
  have hblock (t : Fin R' → Fin (N + 1) × Residue pF × Residue pK) (i : Fin R') :
      SketchBits.block pF pK k i.val
        (Word.list (fineBits (coordsOf rfl).toAddEquiv (coordsOf rfl).toAddEquiv hk R' t)) =
          Word.list (tripleBits (coordsOf rfl).toAddEquiv (coordsOf rfl).toAddEquiv k (t i)) := by
    rw [SketchBits.block, take_drop_list]
    exact congrArg List.ofFn (funext fun s => fineBits_apply _ _ hk t i s)
  change (SketchBits.decodeList pF pK R' k (bits pF.length N) (SketchBits.point pF.length R v.list)
    _ _).bind (toAddress N) = (List.finRange R').findSome? fun i =>
      readPair (coordsOf rfl).toAddEquiv (residue pK (SketchBits.point pF.length R v.list))
        (t i) (t' i)
  rw [SketchBits.decodeList, findSome?_finRange, findSome?_bind]
  · congr 1
    funext i
    rw [hblock, hblock, readBits_tripleBits rfl rfl hb hN hk hu]
  · intro i o h
    rw [hblock, hblock] at h
    refine isSome_toAddress_of_readBits hN ?_ ?_ h <;>
    · rw [list_tripleBits_coordsOf, (parts_append (length_bits _ _) (length_wordOf _ _)).2.1]
      exact length_wordOf _ _

/-- The sketch on bits makes the predictions of the sketch of `Sketch.lean`. -/
theorem output_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (hN : N < 2 ^ ℓ) (hk : N + 1 ≤ 2 ^ k) (hR : R' ≤ R) (v : Word (2 * ℓ * R + b))
    (x x' : Word N) : (binarySketch N ℓ b R R' k pF pK).output v x x' =
      (sketch (coordsOf hF).toAddEquiv N hR).output (seedOf R pF pK v.list) x x' := by
  rw [Sketch.output, Sketch.output, coarse_binarySketch hF, coarse_binarySketch hF,
    level_binarySketch, fine_binarySketch hF hK hb hN hk hR,
    fine_binarySketch hF hK hb hN hk hR, decode_binarySketch hF hK hb hN hk hR]
  rfl

end Agreement

/-! ### The success probability -/

theorem Sketch.Simple.of_eq {N ℓ m c f d : ℕ} {S S' : Sketch N ℓ (Word m) (Word c) (Word f)}
    (h : S'.Simple d) (hc : ∀ v x, S.coarse v x = S'.coarse v x)
    (hf : ∀ v a x, S.fine v a x = S'.fine v a x) : S.Simple d where
  coarse v i := (h.coarse v i).congr fun x => by rw [hc]
  fine v a i := (h.fine v a i).congr fun x => by rw [hf]
  reads j := by
    obtain ⟨v, i, hv⟩ := h.reads j
    exact ⟨v, i, fun x => by rw [hc]; exact hv x⟩

section Probability

variable {N ℓ b R R' k : ℕ} {pF pK : List Bool}

theorem mapA_append_mapB (ℓ i : ℕ) (L : List Bool) :
    (L.drop (2 * ℓ * i)).take (2 * ℓ) = SketchBits.mapA ℓ L i ++ SketchBits.mapB ℓ L i := by
  rw [SketchBits.mapA, SketchBits.mapB, ← List.drop_drop, ← List.take_add, two_mul ℓ]

/-- "The seed `v` consists of the `R` pairs of affine coefficients followed by `u`." -/
theorem seed_list (L : List Bool) : ((List.range R).flatMap fun i =>
    SketchBits.mapA ℓ L i ++ SketchBits.mapB ℓ L i) ++ SketchBits.point ℓ R L = L := by
  simp only [← mapA_append_mapB]
  exact flatMap_take_drop L (2 * ℓ) R

theorem seedOf_injective (hF : pF.length = ℓ) (hK : pK.length = b) :
    Function.Injective fun v : Word (2 * ℓ * R + b) => seedOf R pF pK v.list := by
  subst hF hK
  intro v v' h
  have h : seedOf R pF pK v.list = seedOf R pF pK v'.list := h
  have hL := Word.length_list v
  have hL' := Word.length_list v'
  refine Word.list_injective ?_
  rw [← seed_list (R := R) (ℓ := pF.length) v.list, ← seed_list (R := R) (ℓ := pF.length) v'.list]
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [seedOf] at h₁ h₂
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    have := congrFun h₁ ⟨i, hi⟩
    simp only [Prod.mk.injEq] at this
    rw [residue_injOn (length_mapA hL hi) (length_mapA hL' hi) this.1,
      residue_injOn (length_mapB hL hi) (length_mapB hL' hi) this.2]
  · exact residue_injOn (length_point hL) (length_point hL') h₂

theorem seedOf_bijective (hF : pF.length = ℓ) (hK : pK.length = b) :
    Function.Bijective fun v : Word (2 * ℓ * R + b) => seedOf R pF pK v.list := by
  refine (seedOf_injective hF hK).bijective_of_nat_card_le (le_of_eq ?_)
  simp only [Nat.card_prod, Nat.card_fun, natCard_residue, hF, hK, Nat.card_fin]
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

variable [NeZero ℓ] [Fact (Irreducible (poly pF))] [Fact (Irreducible (poly pK))]

/-- The bits of the sketch on bits have small depth, as in `SimpleSketch.lean`. -/
theorem simple_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (hN : 2 * N ≤ 2 ^ ℓ) (hk : N + 1 ≤ 2 ^ k) (hR : R' ≤ R) (hR₁ : 1 ≤ R) :
    (binarySketch N ℓ b R R' k pF pK).Simple (8 * ℓ + 3 * k + 4) := by
  have := charP_residue pF
  have hN' : N < 2 ^ ℓ := by have := Nat.one_le_two_pow (n := ℓ); omega
  let seed := Equiv.ofBijective _ (seedOf_bijective (R := R) hF hK)
  refine (simple_encode (K := Residue pK) (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv hN hR
    hR₁ hk seed).of_eq (fun v x => ?_) fun v a x => ?_
  · rw [coarse_binarySketch hF]
    rfl
  · rw [fine_binarySketch hF hK hb hN' hk hR]
    rfl

/-- The sketch on bits succeeds with the probability of the sketch of `Sketch.lean`. -/
theorem le_Pr_recovers_binarySketch (hF : pF.length = ℓ) (hK : pK.length = b) (hb : 1 ≤ b)
    (hN : 2 * N ≤ 2 ^ ℓ) (hk : N + 1 ≤ 2 ^ k) (hR : R' ≤ R) {x x' : Word N} (hx : x ≠ x') :
    1 - (lowerTail R (3 / 16) (by norm_num) (by norm_num) +
      upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
        R' * N / 2 ^ b) ≤
      Pr (uniform (Word (2 * ℓ * R + b)))
        {v | (binarySketch N ℓ b R R' k pF pK).Recovers v x x'} := by
  classical
  have := charP_residue pF
  have := charP_residue pK
  let _ : Fintype (Residue pK) := Fintype.ofFinite _
  have hcard : Fintype.card (Residue pK) = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, natCard_residue, hK]
  have hN' : N < 2 ^ ℓ := by have := Nat.one_le_two_pow (n := ℓ); omega
  let seed := Equiv.ofBijective _ (seedOf_bijective (R := R) hF hK)
  have h := le_Pr_recovers_encode (K := Residue pK) (coordsOf hF).toAddEquiv hN hR seed
    (coarseBits R ℓ) (fineBits (coordsOf hF).toAddEquiv (coordsOf hK).toAddEquiv hk R') hx
  rw [hcard] at h
  push_cast at h
  refine h.trans_eq (congrArg _ (Set.ext fun v => ?_))
  change Sketch.Recovers _ v x x' ↔ Sketch.Recovers _ v x x'
  rw [Sketch.recovers_encode]
  simp only [Sketch.Recovers, output_binarySketch hF hK hb hN' hk hR]
  rfl

end Probability

/-! ### The parameters -/

/-- The degree `b = ⌈log(DN)⌉` of the field of the fingerprints. "Set `b = ⌈log(4NR'/η)⌉`": here
`D` is an integer at least `4R'/η`, so that `b` is computable from `N` and still
`R'N/2^b ≤ η/4`. "Other integer choices meeting the same probability bounds work as well." -/
def printDegree (D N : ℕ) : ℕ := Nat.clog 2 (D * N)

theorem clog_mul_le (D N : ℕ) : Nat.clog 2 (D * N) ≤ Nat.clog 2 D + Nat.clog 2 (2 * N) := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two D)
    ((Nat.le_mul_of_pos_left N two_pos).trans (Nat.le_pow_clog one_lt_two _))

instance clog_neZero {N : ℕ} [NeZero N] : NeZero (Nat.clog 2 (2 * N)) :=
  ⟨(Nat.clog_pos one_lt_two (by have := NeZero.one_le (n := N); omega)).ne'⟩

/-- **The sketch of Lemma 4.1, computed on bits.** For the constants `R, R', D` of `η` it has
`ℓ = ⌈log(2N)⌉` levels, counts of `⌈log(N+1)⌉` bits, and fields `𝔽_{2^ℓ}` and `𝔽_{2^b}` with
`b = ⌈log(DN)⌉`, whose moduli are found by exhaustive search. -/
def explicitSketch (R R' D N : ℕ) [NeZero N] :
    Sketch N (Nat.clog 2 (2 * N)) (Word (2 * Nat.clog 2 (2 * N) * R + printDegree D N))
      (Word (R * Nat.clog 2 (2 * N)))
      (Word (R' * (Nat.clog 2 (N + 1) + Nat.clog 2 (2 * N) + printDegree D N))) :=
  binarySketch N (Nat.clog 2 (2 * N)) (printDegree D N) R R' (Nat.clog 2 (N + 1))
    (modulus (Nat.clog 2 (2 * N))) (modulus (printDegree D N))

/-- The choice of the constants of Appendix C, with `b = ⌈log(DN)⌉`. -/
theorem exists_explicit_parameters {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) :
    ∃ R R' D : ℕ, R' ≤ R ∧ 1 ≤ R' ∧ 2 ≤ D ∧ ∀ N : ℕ, 1 ≤ N →
      lowerTail R (3 / 16) (by norm_num) (by norm_num) +
        upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
          (R' : ℝ) * N / 2 ^ printDegree D N ≤ η := by
  obtain ⟨R', hR'⟩ : ∃ R', R' = ⌈256 / 15 * Real.log (12 / η)⌉₊ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max R' ⌈128 * Real.log (4 / η)⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⌈4 * R' / η⌉₊ := ⟨_, rfl⟩
  have hlog₁₂ : 0 < Real.log (12 / η) := Real.log_pos (by rw [lt_div_iff₀ h₀]; linarith)
  have hR'₁ : 1 ≤ R' := hR' ▸ Nat.ceil_pos.mpr (by positivity)
  have hR'₀ : (1 : ℝ) ≤ R' := Nat.one_le_cast.mpr hR'₁
  have hD₀ : 4 * R' / η ≤ D := hD ▸ Nat.le_ceil _
  have hD₂ : 2 ≤ D := by
    have : (8 : ℝ) < 4 * R' / η := by rw [lt_div_iff₀ h₀]; nlinarith
    exact_mod_cast (show (2 : ℝ) ≤ D by linarith)
  refine ⟨R, R', D, hR ▸ le_max_left _ _, hR'₁, hD₂, fun N hN => ?_⟩
  have hN₀ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h2b : ((D * N : ℕ) : ℝ) ≤ 2 ^ printDegree D N := by
    exact_mod_cast Nat.le_pow_clog one_lt_two (D * N)
  push_cast at h2b
  -- "Each of the three error bounds is then at most `η/4`."
  have hexp : Real.exp (-(R / 128)) ≤ η / 4 := by
    have h₂ : 128 * Real.log (4 / η) ≤ R :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hR ▸ le_max_right _ _))
    have h₃ : -((R : ℝ) / 128) ≤ Real.log (η / 4) := by
      rw [← inv_div 4 η, Real.log_inv]
      linarith
    exact (Real.exp_le_exp.mpr h₃).trans_eq (Real.exp_log (by positivity))
  have hmaps : 3 * (241 / 256 : ℝ) ^ R' ≤ η / 4 := by
    have h₂ : 256 / 15 * Real.log (12 / η) ≤ R' := hR' ▸ Nat.le_ceil _
    have h₃ : (241 / 256 : ℝ) ^ R' ≤ Real.exp (-(15 / 256) * R') := by
      rw [mul_comm, Real.exp_natCast_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      linarith [Real.add_one_le_exp (-(15 / 256) : ℝ)]
    have h₄ : -(15 / 256) * (R' : ℝ) ≤ Real.log (η / 12) := by
      rw [← inv_div 12 η, Real.log_inv]
      linarith
    have h₅ := (Real.exp_le_exp.mpr h₄).trans_eq (Real.exp_log (show 0 < η / 12 by positivity))
    linarith
  -- "A union bound over the `R'` candidates gives at most `R'N/2^b ≤ η/4`."
  have hprint : (R' : ℝ) * N / 2 ^ printDegree D N ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ h₀] at hD₀
    nlinarith
  linarith [lowerTail_le_exp (r := R), upperTail_le_exp (r := R)]

/-- **Lemma 4.1 with an explicit sketch.** For fixed `η` there are constants `R, R', D` such that
the sketch computed on bits has `O_η(ℓ)` bits in its seed, its coarse string and each fine block,
every reported bit has depth `O(ℓ)`, and it recovers a disagreement with probability at least
`1 − η`. -/
theorem explicitSketch_spec {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) :
    ∃ R R' D A : ℕ, R' ≤ R ∧ 1 ≤ R' ∧ 2 ≤ D ∧ ∀ N : ℕ, [NeZero N] →
      2 * Nat.clog 2 (2 * N) * R + printDegree D N ≤ A * Nat.clog 2 (2 * N) ∧
      R * Nat.clog 2 (2 * N) ≤ A * Nat.clog 2 (2 * N) ∧
      R' * (Nat.clog 2 (N + 1) + Nat.clog 2 (2 * N) + printDegree D N) ≤
        A * Nat.clog 2 (2 * N) ∧
      (explicitSketch R R' D N).Simple (15 * Nat.clog 2 (2 * N)) ∧
      ∀ x x' : Word N, x ≠ x' →
        1 - η ≤ Pr (uniform _) {v | (explicitSketch R R' D N).Recovers v x x'} := by
  obtain ⟨R, R', D, hR, hR', hD, herr⟩ := exists_explicit_parameters h₀ h₁
  refine ⟨R, R', D, 2 * R + 1 + Nat.clog 2 D + R' * (3 + Nat.clog 2 D), hR, hR', hD,
    fun N _ => ?_⟩
  have hN : 1 ≤ N := NeZero.one_le
  set ℓ := Nat.clog 2 (2 * N) with hℓ
  have hℓ₁ : 1 ≤ ℓ := NeZero.one_le
  have hNℓ : 2 * N ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two _
  have hk : Nat.clog 2 (N + 1) ≤ ℓ := Nat.clog_mono_right 2 (by omega)
  have hb := clog_mul_le D N
  have hb₁ : 1 ≤ printDegree D N := Nat.clog_pos one_lt_two (by nlinarith)
  obtain ⟨hFl, hFi⟩ := modulus_spec hℓ₁
  obtain ⟨hKl, hKi⟩ := modulus_spec hb₁
  have : Fact (Irreducible (poly (modulus ℓ))) := ⟨hFi⟩
  have : Fact (Irreducible (poly (modulus (printDegree D N)))) := ⟨hKi⟩
  have hc : Nat.clog 2 D ≤ Nat.clog 2 D * ℓ := Nat.le_mul_of_pos_right _ hℓ₁
  change printDegree D N ≤ Nat.clog 2 D + ℓ at hb
  refine ⟨?_, ?_, ?_, ?_, fun x x' hx => ?_⟩
  · calc 2 * ℓ * R + printDegree D N ≤ 2 * ℓ * R + (ℓ + Nat.clog 2 D * ℓ) := by omega
      _ = (2 * R + 1 + Nat.clog 2 D) * ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right ℓ (Nat.le_add_right _ _)
  · exact Nat.mul_le_mul_right ℓ (by omega)
  · calc R' * (Nat.clog 2 (N + 1) + ℓ + printDegree D N) ≤ R' * (3 * ℓ + Nat.clog 2 D * ℓ) :=
          Nat.mul_le_mul_left R' (by omega)
      _ = R' * (3 + Nat.clog 2 D) * ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right ℓ (Nat.le_add_left _ _)
  · have hs := simple_binarySketch hFl hKl hb₁ hNℓ (Nat.le_pow_clog one_lt_two _) hR (hR'.trans hR)
    exact ⟨fun v i => (hs.coarse v i).mono (by omega), fun v a i => (hs.fine v a i).mono (by omega),
      hs.reads⟩
  · exact le_trans (by linarith [herr N hN]) (le_Pr_recovers_binarySketch hFl hKl hb₁ hNℓ
      (Nat.le_pow_clog one_lt_two _) hR hx)

end TrulyConcurrentDebate
