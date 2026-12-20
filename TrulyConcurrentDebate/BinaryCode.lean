module

public import TrulyConcurrentDebate.Machine.Field

/-!
# The encoding of a row in binary

The encoding of §5 with an explicit field, explicit points and an explicit basis, so that the judge
can recompute an encoded bit. "Regard the `k` input bits as coefficients of a polynomial of
degree below `k` over `𝔽_{2^c}`, `c = ⌈log(2k)⌉`. Evaluate it at `2k` distinct fixed points and
replace each value by its inner products with all `c`-bit vectors." The field is
`Residue (codeModulus k)`, the point numbered `a` is the residue of the bits of `a`, and the
basis is that of `coords`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine BitField

/-! ### The field -/

/-- The modulus of the field of the code for `k`-bit rows. -/
def codeModulus (k : ℕ) : List Bool := modulus (codeDegree k)

theorem codeModulus_spec {k : ℕ} (hk : 1 ≤ k) :
    (codeModulus k).length = codeDegree k ∧ Irreducible (poly (codeModulus k)) :=
  modulus_spec (codeDegree_pos hk)

theorem fact_codeModulus {k : ℕ} (hk : 1 ≤ k) : Fact (Irreducible (poly (codeModulus k))) :=
  ⟨(codeModulus_spec hk).2⟩

/-- The coordinates of a residue, numbered by `Fin c` for a modulus of length `c`. -/
noncomputable def coordsOf {p : List Bool} {c : ℕ} (h : p.length = c) :
    Residue p ≃ₗ[ZMod 2] Fin c → ZMod 2 :=
  (coords p).trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h.symm))

theorem coordsOf_residue {p w : List Bool} {c : ℕ} (h : p.length = c) (hw : w.length = c)
    (i : Fin c) : coordsOf h (residue p w) i = toF₂ (w[i.val]'(hw ▸ i.isLt)) := by
  change coords p (residue p w) (finCongr h.symm i) = _
  rw [coords_residue (hw.trans h.symm)]
  rfl

theorem ofBit_eq_algebraMap (p : List Bool) (b : Bool) :
    ofBit p b = algebraMap (ZMod 2) (Residue p) (toF₂ b) := by
  cases b <;> simp [ofBit]

/-- The point of evaluation numbered `a`. -/
noncomputable def codePoint (k : ℕ) (a : Fin (2 * k)) : Residue (codeModulus k) :=
  residue _ (bits (codeDegree k) a)

theorem codePoint_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (codePoint k) := by
  intro a a' h
  have hlen := (codeModulus_spec hk).1
  have h₁ := residue_injOn (p := codeModulus k) (by rw [length_bits, hlen])
    (by rw [length_bits, hlen]) h
  have hpow : 2 * k ≤ 2 ^ codeDegree k := Nat.le_pow_clog one_lt_two _
  exact Fin.ext (bits_injOn (by omega) (by omega) h₁)

/-! ### Bits and sums -/

theorem toF₂_and (a b : Bool) : toF₂ (a && b) = toF₂ a * toF₂ b := by
  cases a <;> cases b <;> simp

theorem toF₂_inner {y v : List Bool} (h : y.length = v.length) :
    toF₂ (inner y v) = ∑ i : Fin v.length, toF₂ (y[i.val]'(lt_of_lt_of_eq i.isLt h.symm)) *
      toF₂ v[i] := by
  induction v generalizing y with
  | nil =>
    obtain rfl : y = [] := List.length_eq_zero_iff.mp h
    rfl
  | cons b v ih =>
    cases y with
    | nil => simp at h
    | cons a y =>
      have h' : y.length = v.length := by simpa using h
      change toF₂ (xor (a && b) (inner y v)) = _
      rw [toF₂_xor, toF₂_and, ih h']
      exact (Fin.sum_univ_succ (n := v.length) fun i =>
        toF₂ ((a :: y)[i.val]'(by have := i.isLt; simp; omega)) *
          toF₂ ((b :: v)[i.val]'(by have := i.isLt; simp; omega))).symm

theorem eval_rowPolynomial {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ}
    (u : Fin k → ZMod 2) (z : F) :
    (rowPolynomial (F := F) u).eval z = ∑ i, algebraMap (ZMod 2) F (u i) * z ^ i.val := by
  simp [rowPolynomial, Polynomial.eval_finsetSum]

/-- The binary evaluation is the evaluation of the row polynomial. -/
theorem residue_eval_ofFn {k : ℕ} {p z : List Bool} [Fact (Irreducible (poly p))]
    (hp : 1 ≤ p.length) (hz : z.length = p.length) (u : Fin k → Bool) :
    residue p (eval p z (List.ofFn u)) =
      (rowPolynomial (F := Residue p) (lift u)).eval (residue p z) := by
  rw [residue_eval hp hz, eval_rowPolynomial]
  refine (Fin.sum_congr' (fun i : Fin (List.ofFn u).length =>
    ofBit p (List.ofFn u)[i] * residue p z ^ i.val) (List.length_ofFn).symm).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ofBit_eq_algebraMap, lift]

/-! ### The encoding -/

/-- A vector of `𝔽₂` as a word. -/
def vectorWord {c : ℕ} (v : Fin c → ZMod 2) : List Bool := List.ofFn fun i => decide (v i = 1)

/-- **The encoding of §5 in binary.** The encoded bit of the row `u` at the point numbered `a` and
the vector `y`. -/
def encodeBits (k : ℕ) (u : List Bool) (a : ℕ) (y : List Bool) : Bool :=
  inner y (eval (codeModulus k) (bits (codeDegree k) a) u)

theorem toF₂_encodeBits {k : ℕ} (hk : 1 ≤ k) [Fact (Irreducible (poly (codeModulus k)))]
    (u : Fin k → Bool) (h : Place k) :
    toF₂ (encodeBits k (List.ofFn u) h.1 (vectorWord h.2)) =
      encodeRow (codePoint k) (coordsOf (codeModulus_spec hk).1).toLinearMap (lift u) h := by
  have hlen := (codeModulus_spec hk).1
  have hp : 1 ≤ (codeModulus k).length := hlen ▸ codeDegree_pos hk
  have hz : (bits (codeDegree k) h.1).length = (codeModulus k).length := by
    rw [length_bits, hlen]
  have hv := length_eval hp hz (u := List.ofFn u)
  have hy : (vectorWord h.2).length = (eval (codeModulus k) (bits (codeDegree k) h.1)
      (List.ofFn u)).length := by rw [vectorWord, List.length_ofFn, hv, hlen]
  rw [encodeBits, toF₂_inner hy]
  refine (Fin.sum_congr' (fun i : Fin (eval (codeModulus k) (bits (codeDegree k) h.1)
    (List.ofFn u)).length => _) (hv.trans hlen).symm).symm.trans ?_
  change _ = ∑ i, coordsOf hlen ((rowPolynomial (lift u)).eval (codePoint k h.1)) i * h.2 i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [codePoint, ← residue_eval_ofFn hp hz, coordsOf_residue hlen (hv.trans hlen)]
  simp only [vectorWord, Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn, toF₂_decide]
  exact mul_comm _ _

/-- **The encoding `Enc` of §5**, with explicit field, points and basis. -/
noncomputable def binaryCode (k : ℕ) (hk : 1 ≤ k) : RowCode k :=
  haveI := fact_codeModulus hk
  Classical.choose (exists_rowCode_of_points hk (codePoint_injective hk)
    (coordsOf (codeModulus_spec hk).1))

/-- The encoded bits are computed by `encodeBits`. -/
theorem enc_binaryCode {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) (h : Place k) :
    (binaryCode k hk).enc u h = encodeBits k (List.ofFn u) h.1 (vectorWord h.2) := by
  have := fact_codeModulus hk
  have := Classical.choose_spec (exists_rowCode_of_points hk (codePoint_injective hk)
    (coordsOf (codeModulus_spec hk).1)) u h
  rw [binaryCode, this, ← toF₂_encodeBits hk]
  exact decide_toF₂ _

/-- **The encoding `Enc` of §5**, with the input bits read from last to first. "Regard the `k` input
bits as coefficients of a polynomial": here the last bit is the constant coefficient, so that the
value at the point zero is the last input bit. -/
noncomputable def revCode (k : ℕ) (hk : 1 ≤ k) : RowCode k where
  enc u h := (binaryCode k hk).enc (u ∘ Fin.rev) h
  coeff h i := (binaryCode k hk).coeff h (Fin.rev i)
  enc_eq u h := by
    rw [(binaryCode k hk).enc_eq]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Fin.revPerm]
  distance u u' huu := (binaryCode k hk).distance _ _ fun h =>
    huu (funext fun i => by simpa using congrFun h (Fin.rev i))
  decoder i h := (binaryCode k hk).decoder (Fin.rev i) h
  dec_eq u i := by simpa using (binaryCode k hk).dec_eq (u ∘ Fin.rev) (Fin.rev i)

theorem ofFn_rev {k : ℕ} (u : Fin k → Bool) :
    List.ofFn (fun i => u (Fin.rev i)) = (List.ofFn u).reverse :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp at h₁
    omega

/-- The encoded bits are computed by `encodeBits` on the reversed row. -/
theorem enc_revCode {k : ℕ} (hk : 1 ≤ k) (u : Fin k → Bool) (h : Place k) :
    (revCode k hk).enc u h = encodeBits k (List.ofFn u).reverse h.1 (vectorWord h.2) := by
  change (binaryCode k hk).enc (u ∘ Fin.rev) h = _
  rw [enc_binaryCode, Function.comp_def, ofFn_rev]

/-! ### Running time -/

theorem two_pow_codeDegree_le (k : ℕ) : 2 ^ codeDegree k ≤ 4 * k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [codeDegree]
  · have h := Nat.pow_pred_clog_lt_self 2 (x := 2 * k) (by omega)
    have hpos := codeDegree_pos hk
    have h₂ : 2 ^ codeDegree k = 2 * 2 ^ (Nat.clog 2 (2 * k)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one]
      exact congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
    omega

section Time

variable {α : Type} [Coded α] {k a : Memory × α → ℕ} {u y : Memory × α → List Bool}

@[fun_prop]
theorem Machine.Feasible.codeDegree (hk : Feasible k) :
    Feasible fun x => TrulyConcurrentDebate.codeDegree (k x) := by
  unfold TrulyConcurrentDebate.codeDegree
  fun_prop

/-- "Exhaustive search for irreducible polynomials … takes polynomial time." -/
@[fun_prop]
theorem Machine.Feasible.codeModulus (hk : Feasible k) :
    Feasible fun x => TrulyConcurrentDebate.codeModulus (k x) := by
  unfold TrulyConcurrentDebate.codeModulus
  exact Feasible.fieldModulus (by fun_prop) (m := fun x => 4 * k x + 1) (by fun_prop)
    fun x => two_pow_codeDegree_le _

@[fun_prop]
theorem Machine.Feasible.encodeBits (hk : Feasible k) (hu : Feasible u) (ha : Feasible a)
    (hy : Feasible y) :
    Feasible fun x => TrulyConcurrentDebate.encodeBits (k x) (u x) (a x) (y x) := by
  unfold TrulyConcurrentDebate.encodeBits
  fun_prop

end Time

end TrulyConcurrentDebate
