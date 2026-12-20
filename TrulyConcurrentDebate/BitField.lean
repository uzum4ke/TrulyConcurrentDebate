module

public import TrulyConcurrentDebate.RowCode
public import TrulyConcurrentDebate.Machine.Program
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Field arithmetic on bit strings

Explicit algorithms for the fields `𝔽_{2^d}` of the paper, as Proposition 7.3 needs them. An element
is a list of `d` bits, the coefficients of `1, X, …, X^{d-1}` with the highest first, and products
are reduced modulo a polynomial of degree `d`. "Exhaustive search for irreducible polynomials" finds
the modulus. The paper tests "factors up to half the degree". Here a candidate is accepted if every
nonzero residue has an inverse, which is equivalent by `AdjoinRoot.isField_iff_irreducible`.

Everything in the first section is a function of lists of bits and refers to no field.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Polynomial

/-! ### The algorithms -/

namespace BitField

/-- The bitwise sum of two words. -/
def add (u v : List Bool) : List Bool := List.zipWith xor u v

/-- The word of `d` zeros. -/
def zero (d : ℕ) : List Bool := List.replicate d false

/-- The element one. -/
def one (d : ℕ) : List Bool := List.replicate (d - 1) false ++ [true]

/-- The product with `X` modulo `X^d + p`. -/
def shift (p v : List Bool) : List Bool :=
  if v.headD false then add (v.tail ++ [false]) p else v.tail ++ [false]

/-- The product modulo `X^d + p`, by Horner's rule. -/
def mul (p u v : List Bool) : List Bool :=
  u.foldl (fun a b => if b then add (shift p a) v else shift p a) (zero p.length)

/-- The power of `z` whose exponent has the given bits, least significant first, "by repeated
squaring". -/
def pow (p z e : List Bool) : List Bool :=
  e.foldr (fun b a => if b then mul p (mul p a a) z else mul p a a) (one p.length)

/-- The value at `z` of the polynomial whose coefficients are the given bits. -/
def eval (p z u : List Bool) : List Bool :=
  u.foldr (fun b a => if b then add (mul p a z) (one p.length) else mul p a z) (zero p.length)

/-- The inner product of two words. -/
def inner (u v : List Bool) : Bool := (List.zipWith and u v).foldr xor false

/-- The `d` lowest bits of a number, least significant first. -/
def bits (d n : ℕ) : List Bool := (List.range d).map n.testBit

/-- All words of `d` bits, in the order of the numbers that they write. -/
def words (d : ℕ) : List (List Bool) := (List.range (2 ^ d)).map (bits d)

/-- Whether `X^d + p` is a modulus for which every nonzero residue has an inverse. -/
def isModulus (d : ℕ) (p : List Bool) : Bool :=
  (words d).all fun u => u == zero d || (words d).any fun v => mul p u v == one d

/-- "Exhaustive search for irreducible polynomials". -/
def modulus (d : ℕ) : List Bool := ((words d).find? (isModulus d)).getD (zero d)

/-- The inverse of a nonzero element of a field, its power with exponent `2^d - 2`. -/
def inv (p u : List Bool) : List Bool := pow p u (false :: List.replicate (p.length - 1) true)

/-! ### Lengths and words -/

@[simp] theorem length_zero (d : ℕ) : (zero d).length = d := List.length_replicate

theorem length_one {d : ℕ} (hd : 1 ≤ d) : (one d).length = d := by simp [one]; omega

theorem length_add {u v : List Bool} {d : ℕ} (hu : u.length = d) (hv : v.length = d) :
    (add u v).length = d := by simp [add, hu, hv]

theorem length_shift {p v : List Bool} (hp : 1 ≤ p.length) (hv : v.length = p.length) :
    (shift p v).length = p.length := by
  have : (v.tail ++ [false]).length = p.length := by simp [hv]; omega
  rw [shift]
  split
  · exact length_add this rfl
  · exact this

theorem length_mul {p u v : List Bool} (hp : 1 ≤ p.length) (hv : v.length = p.length) :
    (mul p u v).length = p.length := by
  have (a : List Bool) (ha : a.length = p.length) : (u.foldl (fun a b =>
      if b then add (shift p a) v else shift p a) a).length = p.length := by
    induction u generalizing a with
    | nil => exact ha
    | cons b u ih =>
      refine ih _ ?_
      cases b
      · exact length_shift hp ha
      · exact length_add (length_shift hp ha) hv
  exact this _ (length_zero _)

theorem length_pow {p z e : List Bool} (hp : 1 ≤ p.length) (hz : z.length = p.length) :
    (pow p z e).length = p.length := by
  induction e with
  | nil => exact length_one hp
  | cons b e ih =>
    change (if b then mul p (mul p _ _) z else mul p _ _).length = _
    split
    · exact length_mul hp hz
    · exact length_mul hp ih

theorem length_eval {p z u : List Bool} (hp : 1 ≤ p.length) (hz : z.length = p.length) :
    (eval p z u).length = p.length := by
  induction u with
  | nil => exact length_zero _
  | cons b u ih =>
    change (if b then add (mul p _ z) _ else mul p _ z).length = _
    split
    · exact length_add (length_mul hp hz) (length_one hp)
    · exact length_mul hp hz

@[simp] theorem length_bits (d n : ℕ) : (bits d n).length = d := by simp [bits]

theorem getElem_bits {d n i : ℕ} (h : i < (bits d n).length) : (bits d n)[i] = n.testBit i := by
  simp [bits]

theorem bits_injOn {d n n' : ℕ} (hn : n < 2 ^ d) (hn' : n' < 2 ^ d) (h : bits d n = bits d n') :
    n = n' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < d
  · have h₁ : i < (bits d n).length := by simpa
    have h₂ : i < (bits d n').length := by simpa
    rw [← getElem_bits h₁, ← getElem_bits h₂]
    simp only [h]
  · have hpow : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem exists_bits (w : List Bool) : ∃ n < 2 ^ w.length, bits w.length n = w := by
  refine ⟨Nat.ofBits fun i : Fin w.length => w[i], Nat.ofBits_lt_two_pow _, ?_⟩
  refine List.ext_getElem (length_bits _ _) fun i h₁ h₂ => ?_
  rw [getElem_bits, Nat.testBit_ofBits_lt _ _ h₂]
  rfl

theorem mem_words {d : ℕ} {w : List Bool} : w ∈ words d ↔ w.length = d := by
  rw [words, List.mem_map]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact length_bits _ _
  · rintro rfl
    obtain ⟨n, hn, h⟩ := exists_bits w
    exact ⟨n, List.mem_range.mpr hn, h⟩

theorem length_words (d : ℕ) : (words d).length = 2 ^ d := by simp [words]

/-! ### The ring of residues -/

/-- The polynomial whose coefficients are the given bits, highest first. -/
noncomputable def low : List Bool → (ZMod 2)[X]
  | [] => 0
  | b :: w => C (toF₂ b) * X ^ w.length + low w

/-- The polynomial `X^d + p`. -/
noncomputable def poly (p : List Bool) : (ZMod 2)[X] := X ^ p.length + low p

theorem degree_low_lt (w : List Bool) : (low w).degree < w.length := by
  induction w with
  | nil => simp [low]
  | cons b w ih =>
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (ih.trans ?_))
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · exact_mod_cast Nat.lt_succ_self _

theorem coeff_low (w : List Bool) (n : ℕ) :
    (low w).coeff n = toF₂ (w.reverse.getD n false) := by
  induction w with
  | nil => simp [low]
  | cons b w ih =>
    rw [low, coeff_add, ih, coeff_C_mul, coeff_X_pow, List.reverse_cons]
    rcases lt_trichotomy n w.length with h | h | h
    · rw [List.getD_append _ _ _ _ (by simpa using h), ite_eq_right h.ne, mul_zero, zero_add]
    · subst h
      rw [List.getD_append_right _ _ _ _ (by simp), ite_eq_left rfl, mul_one,
        List.getD_eq_default _ _ (by simp)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simpa using h.le), ite_eq_right h.ne', mul_zero,
        zero_add, List.getD_eq_default _ _ (by simpa using h.le),
        List.getD_eq_default _ _ (by simp; omega)]

theorem monic_poly (p : List Bool) : (poly p).Monic := monic_X_pow_add (degree_low_lt p)

theorem natDegree_poly (p : List Bool) : (poly p).natDegree = p.length := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [poly, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_low_lt p

/-- The residues modulo `X^d + p`. -/
abbrev Residue (p : List Bool) := AdjoinRoot (poly p)

/-- The residue with the given coefficients, highest first. -/
noncomputable def residue (p w : List Bool) : Residue p := AdjoinRoot.mk (poly p) (low w)

variable {p : List Bool}

theorem two_eq_zero (a : Residue p) : a + a = 0 := by
  have : (2 : Residue p) = 0 := by
    have h : algebraMap (ZMod 2) (Residue p) 2 = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
    rwa [map_ofNat] at h
  rw [← two_mul, this, zero_mul]

/-- A bit as a residue. -/
noncomputable def ofBit (p : List Bool) (b : Bool) : Residue p := if b then 1 else 0

theorem mk_C_toF₂ (b : Bool) : AdjoinRoot.mk (poly p) (C (toF₂ b)) = ofBit p b := by
  cases b <;> simp [ofBit]

@[simp] theorem residue_nil : residue p [] = 0 := map_zero _

theorem residue_cons (b : Bool) (w : List Bool) :
    residue p (b :: w) = ofBit p b * AdjoinRoot.root (poly p) ^ w.length + residue p w := by
  rw [residue, low, map_add, map_mul, map_pow, mk_C_toF₂, AdjoinRoot.mk_X, residue]

theorem residue_append_false (w : List Bool) :
    residue p (w ++ [false]) = residue p w * AdjoinRoot.root (poly p) := by
  induction w with
  | nil => simp [residue_cons, ofBit]
  | cons b w ih =>
    rw [List.cons_append, residue_cons, residue_cons, ih, List.length_append, List.length_singleton]
    ring

@[simp] theorem residue_zero (d : ℕ) : residue p (zero d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [zero, List.replicate_succ, residue_cons, ← zero, ih, ofBit]
    simp

@[simp] theorem residue_one (d : ℕ) : residue p (one d) = 1 := by
  rw [one]
  induction d - 1 with
  | zero => simp [residue_cons, ofBit]
  | succ d ih => rw [List.replicate_succ, List.cons_append, residue_cons, ih, ofBit]; simp

theorem residue_add {u v : List Bool} (h : u.length = v.length) :
    residue p (add u v) = residue p u + residue p v := by
  induction u generalizing v with
  | nil =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp h.symm
    simp [add]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : u.length = v.length := Nat.succ_injective h
      have hlen : (add u v).length = v.length := length_add h' rfl
      change residue p (xor a b :: add u v) = _
      have hbit : ofBit p (xor a b) = ofBit p a + ofBit p b := by
        cases a <;> cases b <;> simp [ofBit, two_eq_zero]
      rw [residue_cons, residue_cons, residue_cons, ih h', hlen, h', hbit]
      ring

theorem root_pow : AdjoinRoot.root (poly p) ^ p.length = residue p p := by
  have h : AdjoinRoot.mk (poly p) (poly p) = 0 := AdjoinRoot.mk_self
  have h' : AdjoinRoot.mk (poly p) (X ^ p.length + low p) = 0 := h
  rw [map_add, map_pow, AdjoinRoot.mk_X] at h'
  have h₂ := two_eq_zero (residue p p)
  exact add_right_cancel (h'.trans h₂.symm)

theorem residue_shift (hp : 1 ≤ p.length) {v : List Bool} (hv : v.length = p.length) :
    residue p (shift p v) = residue p v * AdjoinRoot.root (poly p) := by
  cases v with
  | nil => simp at hv; omega
  | cons b w =>
    have hw : w.length + 1 = p.length := hv
    rw [residue_cons, add_mul, mul_assoc, ← pow_succ, hw, root_pow, ← residue_append_false]
    cases b
    · simp [shift, ofBit]
    · simp only [shift, List.headD_cons, ite_true, List.tail_cons]
      rw [residue_add (by simpa using hw), ofBit, ite_eq_left rfl, one_mul, add_comm]

theorem residue_mul (hp : 1 ≤ p.length) (u : List Bool) {v : List Bool}
    (hv : v.length = p.length) : residue p (mul p u v) = residue p u * residue p v := by
  have h (a : List Bool) (ha : a.length = p.length) : residue p (u.foldl (fun a b =>
      if b then add (shift p a) v else shift p a) a) =
        residue p a * AdjoinRoot.root (poly p) ^ u.length + residue p u * residue p v := by
    induction u generalizing a with
    | nil => simp
    | cons b u ih =>
      have hs := length_shift hp ha
      rw [List.foldl_cons, residue_cons, List.length_cons]
      cases b
      · refine (ih _ hs).trans ?_
        rw [residue_shift hp ha, ofBit]
        simp only [Bool.false_eq_true, ite_false]
        ring
      · refine (ih _ (length_add hs hv)).trans ?_
        rw [residue_add (hs.trans hv.symm), residue_shift hp ha, ofBit]
        simp only [ite_true]
        ring
  refine (h _ (length_zero _)).trans ?_
  rw [residue_zero, zero_mul, zero_add]

theorem residue_pow (hp : 1 ≤ p.length) {z : List Bool} (hz : z.length = p.length)
    (e : List Bool) : residue p (pow p z e) = residue p z ^ Machine.value e := by
  induction e with
  | nil => simp [pow, Machine.value]
  | cons b e ih =>
    have hlen : (pow p z e).length = p.length := length_pow hp hz
    change residue p (if b then mul p (mul p (pow p z e) (pow p z e)) z
      else mul p (pow p z e) (pow p z e)) = _
    cases b
    · rw [ite_eq_right Bool.false_ne_true, residue_mul hp _ hlen, ih, ← pow_add]
      refine congrArg _ ?_
      simp only [Machine.value, Bool.toNat_false]
      omega
    · rw [ite_eq_left rfl, residue_mul hp _ hz, residue_mul hp _ hlen, ih, ← pow_add, ← pow_succ]
      refine congrArg _ ?_
      simp only [Machine.value, Bool.toNat_true]
      omega

theorem residue_eval (hp : 1 ≤ p.length) {z : List Bool} (hz : z.length = p.length)
    (u : List Bool) : residue p (eval p z u) =
      ∑ i : Fin u.length, ofBit p u[i] * residue p z ^ i.val := by
  induction u with
  | nil => simp [eval]
  | cons b u ih =>
    have hlen : (eval p z u).length = p.length := length_eval hp hz
    have hstep : residue p (eval p z (b :: u)) =
        residue p (eval p z u) * residue p z + ofBit p b := by
      change residue p (if b then add (mul p (eval p z u) z) (one p.length)
        else mul p (eval p z u) z) = _
      cases b
      · rw [ite_eq_right Bool.false_ne_true, residue_mul hp _ hz]
        simp [ofBit]
      · rw [ite_eq_left rfl, residue_add ((length_mul hp hz).trans (length_one hp).symm),
          residue_mul hp _ hz, residue_one]
        simp [ofBit]
    rw [hstep, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ fun i : Fin (u.length + 1) =>
      ofBit p (b :: u)[i] * residue p z ^ i.val).symm
    rw [Finset.sum_mul, add_comm]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Fin.val_succ, pow_succ, Fin.getElem_fin, List.getElem_cons_succ]
    ring

/-! ### Coordinates -/

/-- The coordinates of a residue, "in a fixed binary basis". They are the bits of its word. -/
noncomputable def coords (p : List Bool) : Residue p ≃ₗ[ZMod 2] Fin p.length → ZMod 2 :=
  (AdjoinRoot.powerBasisAux' (monic_poly p)).equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (Fin.revPerm.trans (finCongr (natDegree_poly p).symm)))

theorem coords_residue {w : List Bool} (hw : w.length = p.length) (i : Fin p.length) :
    coords p (residue p w) i = toF₂ (w[i.val]'(by rw [hw]; exact i.isLt)) := by
  have hdeg : (low w).degree < (poly p).degree := by
    rw [degree_eq_natDegree (monic_poly p).ne_zero, natDegree_poly, ← hw]
    exact degree_low_lt w
  have hi := i.isLt
  change ((low w) %ₘ poly p).coeff (p.length - (i.val + 1)) = _
  rw [(modByMonic_eq_self_iff (monic_poly p)).mpr hdeg, coeff_low,
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hw]; omega), List.getElem_reverse]
  congr 2
  omega

/-- The word of a residue. -/
noncomputable def word (a : Residue p) : List Bool := List.ofFn fun i => decide (coords p a i = 1)

@[simp] theorem length_word (a : Residue p) : (word a).length = p.length := List.length_ofFn

@[simp] theorem residue_word (a : Residue p) : residue p (word a) = a := by
  refine (coords p).injective (funext fun i => ?_)
  rw [coords_residue (length_word a)]
  simp only [word, List.getElem_ofFn]
  exact toF₂_decide _

theorem residue_injOn {u v : List Bool} (hu : u.length = p.length) (hv : v.length = p.length)
    (h : residue p u = residue p v) : u = v := by
  refine List.ext_getElem (hu.trans hv.symm) fun i h₁ h₂ => toF₂_injective ?_
  have hi : i < p.length := hu ▸ h₁
  have := congrFun (congrArg (coords p) h) ⟨i, hi⟩
  rwa [coords_residue hu, coords_residue hv] at this

/-! ### The modulus -/

/-- The search tests irreducibility. -/
theorem isModulus_iff (hp : 1 ≤ p.length) :
    isModulus p.length p = true ↔ Irreducible (poly p) := by
  have hne : (0 : Residue p) ≠ 1 := fun h => by
    have := residue_injOn (p := p) (length_zero _) (length_one hp) (by simpa using h)
    have hlast := congrArg (fun w : List Bool => w.getLast?) this
    simp [zero, one, List.getLast?_replicate] at hlast
  rw [← AdjoinRoot.isField_iff_irreducible, isModulus, List.all_eq_true]
  constructor
  · intro h
    refine ⟨⟨0, 1, hne⟩, mul_comm, fun {a} ha => ?_⟩
    have := h (word a) (mem_words.mpr (length_word a))
    rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
    rcases this with h₀ | ⟨v, hv, h₁⟩
    · refine absurd ?_ ha
      rw [← residue_word a, h₀, residue_zero]
    · refine ⟨residue p v, ?_⟩
      have := congrArg (residue p) (beq_iff_eq.mp h₁)
      rwa [residue_mul hp _ (mem_words.mp hv), residue_word, residue_one] at this
  · intro hF u hu
    rw [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    by_cases hz : residue p u = 0
    · exact .inl (residue_injOn (mem_words.mp hu) (length_zero _) (by rw [hz, residue_zero]))
    · obtain ⟨b, hb⟩ := hF.mul_inv_cancel hz
      refine .inr ⟨word b, mem_words.mpr (length_word b), beq_iff_eq.mpr ?_⟩
      refine residue_injOn (length_mul hp (length_word b)) (length_one hp) ?_
      rw [residue_mul hp _ (length_word b), residue_word, hb, residue_one]

/-- There are irreducible polynomials of every degree. -/
theorem exists_irreducible {d : ℕ} (hd : 1 ≤ d) :
    ∃ p : List Bool, p.length = d ∧ Irreducible (poly p) := by
  let E := GaloisField 2 d
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) E
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  let f := minpoly (ZMod 2) α
  have hf : f.natDegree = d := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
    exact GaloisField.finrank 2 (by omega)
  have hm : f.Monic := minpoly.monic hint
  let p := List.ofFn fun i : Fin d => decide (f.coeff (d - 1 - i) = 1)
  have hp : p.length = d := List.length_ofFn
  refine ⟨p, hp, ?_⟩
  have : poly p = f := by
    ext n
    rw [poly, coeff_add, coeff_X_pow, coeff_low, hp]
    rcases lt_trichotomy n d with h | h | h
    · rw [ite_eq_right h.ne, zero_add, List.getD_eq_getElem _ _ (by simpa [hp] using h),
        List.getElem_reverse]
      simp only [p, List.getElem_ofFn, List.length_ofFn]
      rw [toF₂_decide]
      congr 1
      omega
    · rw [ite_eq_left h, List.getD_eq_default _ _ (by simp [hp, h])]
      have : f.coeff f.natDegree = 1 := hm
      rw [hf] at this
      simp [h, this]
    · rw [ite_eq_right h.ne', List.getD_eq_default _ _ (by simp [hp, h.le]),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  rw [this]
  exact minpoly.irreducible hint

/-- "Finite field degrees are `O_ε(log(N+S+2))`, so exhaustive search for irreducible polynomials …
takes polynomial time." The search succeeds in every degree. -/
theorem modulus_spec {d : ℕ} (hd : 1 ≤ d) :
    (modulus d).length = d ∧ Irreducible (poly (modulus d)) := by
  obtain ⟨p, hp, hirr⟩ := exists_irreducible hd
  have hsome : ((words d).find? (isModulus d)).isSome := by
    rw [List.find?_isSome]
    refine ⟨p, mem_words.mpr hp, ?_⟩
    rw [← hp]
    exact (isModulus_iff (hp ▸ hd)).mpr hirr
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  have hlen : r.length = d := mem_words.mp (List.mem_of_find?_eq_some hr)
  have hmod : modulus d = r := by rw [modulus, hr]; rfl
  rw [hmod]
  refine ⟨hlen, (isModulus_iff (hlen ▸ hd)).mp ?_⟩
  rw [hlen]
  exact List.find?_some hr

theorem value_replicate_true (n : ℕ) : Machine.value (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Machine.value, Bool.toNat_true, pow_succ]
    omega

theorem natCard_residue (p : List Bool) : Nat.card (Residue p) = 2 ^ p.length := by
  rw [Nat.card_congr (coords p).toEquiv]
  simp

theorem length_inv (hp : 1 ≤ p.length) {u : List Bool} (hu : u.length = p.length) :
    (inv p u).length = p.length := length_pow hp hu

theorem residue_inv (hp : 1 ≤ p.length) [Fact (Irreducible (poly p))] {u : List Bool}
    (hu : u.length = p.length) (hz : residue p u ≠ 0) :
    residue p (inv p u) = (residue p u)⁻¹ := by
  have : Finite (Residue p) := Finite.of_equiv _ (coords p).toEquiv.symm
  have := Fintype.ofFinite (Residue p)
  have hcard : Fintype.card (Residue p) = 2 ^ p.length := by
    rw [← Nat.card_eq_fintype_card, natCard_residue]
  have hval : Machine.value (false :: List.replicate (p.length - 1) true) + 1 =
      Fintype.card (Residue p) - 1 := by
    have h₁ := value_replicate_true (p.length - 1)
    have h₂ : 2 ^ p.length = 2 ^ (p.length - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [hcard, h₂, Machine.value, Bool.toNat_false]
    omega
  refine eq_inv_of_mul_eq_one_left ?_
  rw [inv, residue_pow hp hu, ← pow_succ, hval, FiniteField.pow_card_sub_one_eq_one _ hz]

end BitField

end TrulyConcurrentDebate
