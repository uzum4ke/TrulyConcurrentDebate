module

public import TrulyConcurrentDebate.Arithmetic
public import TrulyConcurrentDebate.Sketch

/-!
# The encoding of a row

The binary encoding `Enc` of §5. "Regard the `k` input bits as coefficients of a polynomial of
degree below `k` over `𝔽_{2^c}`, `c = ⌈log(2k)⌉`. Evaluate it at `2k` distinct fixed points and
replace each value by its inner products with all `c`-bit vectors." It is linear, and different
inputs change at least a quarter of the encoded bits.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Bits as elements of the field with two elements -/

/-- A bit as an element of `𝔽₂`. -/
def toF₂ (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem toF₂_false : toF₂ false = 0 := rfl
@[simp] theorem toF₂_true : toF₂ true = 1 := rfl

theorem toF₂_injective : Function.Injective toF₂ := by decide

theorem toF₂_xor (a b : Bool) : toF₂ (xor a b) = toF₂ a + toF₂ b := by revert a b; decide

theorem toF₂_decide (a : ZMod 2) : toF₂ (decide (a = 1)) = a := by revert a; decide

theorem decide_toF₂ (b : Bool) : decide (toF₂ b = 1) = b := by revert b; decide

/-- A sum in `𝔽₂` is a parity. -/
theorem toF₂_fold_xor {ι : Type*} (s : Finset ι) (g : ι → Bool) :
    toF₂ (s.fold xor false g) = ∑ i ∈ s, toF₂ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.fold_insert hi, Finset.sum_insert hi, toF₂_xor, ih]

/-- A linear combination over `𝔽₂` of functions of small depth. -/
theorem hasDepth_linear {N d k : ℕ} {ι : Type*} [Fintype ι] (g : ι → Word N → Bool)
    (hg : ∀ i, HasDepth d (g i)) (hk : Fintype.card ι ≤ 2 ^ k) (A : ι → ZMod 2) :
    HasDepth (d + 2 * k) fun z => decide (∑ i, A i * toF₂ (g i z) = 1) := by
  classical
  refine (hasDepth_fold_xor g hg k (Finset.univ.filter fun i => A i = 1)
    ((Finset.card_le_univ _).trans hk)).congr fun z => ?_
  refine toF₂_injective ?_
  rw [toF₂_decide, toF₂_fold_xor, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize toF₂ (g i z) = b
  generalize A i = a
  revert a b
  decide

/-! ### The code -/

/-- The number of bits in a field element, `c = ⌈log(2k)⌉`. -/
def codeDegree (k : ℕ) : ℕ := Nat.clog 2 (2 * k)

/-- The places of the encoding of a `k`-bit word, a point of evaluation and a `c`-bit vector. -/
abbrev Place (k : ℕ) := Fin (2 * k) × (Fin (codeDegree k) → ZMod 2)

theorem card_place (k : ℕ) : Fintype.card (Place k) = 2 * k * 2 ^ codeDegree k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem codeDegree_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ codeDegree k :=
  Nat.clog_pos one_lt_two (by omega)

theorem card_place_le {k : ℕ} (hk : 1 ≤ k) : Fintype.card (Place k) ≤ 8 * k ^ 2 := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := 2 * k) (by omega)
  have hpos := codeDegree_pos hk
  rw [card_place]
  have h₂ : 2 ^ codeDegree k = 2 * 2 ^ (Nat.clog 2 (2 * k)).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one]
    exact congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
  rw [h₂]
  nlinarith

/-- A nonzero functional `y ↦ ∑ v_i y_i` takes the value one on half of the vectors. "Distinct
values disagree on half the inner products." -/
theorem card_inner_eq_one {c : ℕ} {v : Fin c → ZMod 2} (hv : v ≠ 0) :
    2 * (Finset.univ.filter fun y : Fin c → ZMod 2 => ∑ i, v i * y i = 1).card = 2 ^ c := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi₁ : v i = 1 := by
    have : v i ≠ 0 := hi
    revert this
    generalize v i = a
    revert a
    decide
  have hflip (y : Fin c → ZMod 2) :
      ∑ j, v j * (y + Pi.single i 1 : Fin c → ZMod 2) j = ∑ j, v j * y j + 1 := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (by simp), Pi.single_eq_same, hi₁, mul_one]
  have hcard : (Finset.univ.filter fun y : Fin c → ZMod 2 => ∑ i, v i * y i = 1).card =
      (Finset.univ.filter fun y : Fin c → ZMod 2 => ¬ ∑ i, v i * y i = 1).card := by
    refine Finset.card_equiv (Equiv.addRight (Pi.single i 1)) fun y => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
    rw [hflip]
    generalize ∑ j, v j * y j = a
    revert a
    decide
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c → ZMod 2)))
    fun y => ∑ i, v i * y i = 1
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← hcard] at h
  omega

/-- The encoding `Enc` exists. It is linear over `𝔽₂`, "different raw rows change at least a quarter
of their encoded bits", and it can be decoded by a linear map. -/
structure RowCode (k : ℕ) where
  /-- The encoding. -/
  enc : (Fin k → Bool) → Place k → Bool
  /-- Every encoded bit is a parity of input bits. -/
  coeff : Place k → Fin k → ZMod 2
  enc_eq : ∀ u h, toF₂ (enc u h) = ∑ i, coeff h i * toF₂ (u i)
  /-- "Different raw rows change at least a quarter of their encoded bits." -/
  distance : ∀ u u', u ≠ u' →
    Fintype.card (Place k) ≤ 4 * (Finset.univ.filter fun h => enc u h ≠ enc u' h).card
  /-- Every input bit is a parity of encoded bits. -/
  decoder : Fin k → Place k → ZMod 2
  dec_eq : ∀ u i, toF₂ (u i) = ∑ h, decoder i h * toF₂ (enc u h)

section Construction

open Polynomial

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ}

/-- The polynomial with the given coefficients. -/
noncomputable def rowPolynomial : (Fin k → ZMod 2) →ₗ[ZMod 2] F[X] where
  toFun u := ∑ i, C (algebraMap (ZMod 2) F (u i)) * X ^ i.val
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, algebraMap_smul]

theorem coeff_rowPolynomial (u : Fin k → ZMod 2) (i : Fin k) :
    (rowPolynomial (F := F) u).coeff i = algebraMap (ZMod 2) F (u i) := by
  simp only [rowPolynomial, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
    coeff_X_pow]
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [ite_eq_right fun h => hj (Fin.ext h.symm), mul_zero]) (by simp), ite_eq_left rfl, mul_one]

theorem natDegree_rowPolynomial_lt (hk : 1 ≤ k) (u : Fin k → ZMod 2) :
    (rowPolynomial (F := F) u).natDegree < k := by
  refine Nat.lt_of_le_pred hk (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := i.isLt
  rw [Nat.pred_eq_sub_one]
  omega

/-- The encoding over `𝔽₂`, with points of evaluation `p` and a basis given by `e`. -/
noncomputable def encodeRow {c : ℕ} (p : Fin (2 * k) → F) (e : F →ₗ[ZMod 2] Fin c → ZMod 2) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] Fin (2 * k) × (Fin c → ZMod 2) → ZMod 2 where
  toFun u h := ∑ i, e ((rowPolynomial u).eval (p h.1)) i * h.2 i
  map_add' u v := by
    funext h
    simp only [map_add, eval_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    funext h
    simp only [map_smul, eval_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]

/-- "Distinct polynomials differ at more than half the points." -/
theorem card_encodeRow_le {c : ℕ} (hk : 1 ≤ k) {p : Fin (2 * k) → F} (hp : Function.Injective p)
    (e : F ≃ₗ[ZMod 2] Fin c → ZMod 2) {u : Fin k → ZMod 2} (hu : u ≠ 0) :
    2 * k * 2 ^ c ≤
      4 * (Finset.univ.filter fun h => encodeRow p e.toLinearMap u h = 1).card := by
  classical
  let P := rowPolynomial (F := F) u
  have hP : P ≠ 0 := by
    intro h
    refine hu (funext fun i => ?_)
    have := coeff_rowPolynomial (F := F) u i
    rw [show rowPolynomial u = 0 from h, coeff_zero] at this
    exact (algebraMap (ZMod 2) F).injective (this.symm.trans (map_zero _).symm)
  have hroots : (Finset.univ.filter fun a => P.eval (p a) = 0).card < k := by
    refine lt_of_le_of_lt ?_ (natDegree_rowPolynomial_lt (F := F) hk u)
    calc (Finset.univ.filter fun a => P.eval (p a) = 0).card
        = ((Finset.univ.filter fun a => P.eval (p a) = 0).image p).card :=
          (Finset.card_image_of_injective _ hp).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card fun b hb => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
          rw [Multiset.mem_toFinset, mem_roots hP]
          exact (Finset.mem_filter.mp ha).2
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' P)
  have hgood : k ≤ (Finset.univ.filter fun a => ¬ P.eval (p a) = 0).card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      fun a => P.eval (p a) = 0
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hcount : (Finset.univ.filter fun h => encodeRow p e.toLinearMap u h = 1).card =
      ∑ a, (Finset.univ.filter fun y : Fin c → ZMod 2 =>
        ∑ i, e (P.eval (p a)) i * y i = 1).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    rfl
  have hhalf (a : Fin (2 * k)) (ha : ¬ P.eval (p a) = 0) : 2 ^ c ≤
      2 * (Finset.univ.filter fun y : Fin c → ZMod 2 =>
        ∑ i, e (P.eval (p a)) i * y i = 1).card :=
    (card_inner_eq_one fun h => ha (e.map_eq_zero_iff.mp h)).ge
  have hsum : k * 2 ^ c ≤ 2 * ∑ a, (Finset.univ.filter fun y : Fin c → ZMod 2 =>
        ∑ i, e (P.eval (p a)) i * y i = 1).card := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset
      (fun a => ¬ P.eval (p a) = 0) Finset.univ))
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (2 ^ c) fun a ha =>
      hhalf a (Finset.mem_filter.mp ha).2)
    exact Nat.mul_le_mul_right _ hgood
  rw [hcount]
  nlinarith

end Construction

/-- The coefficients of a row as elements of `𝔽₂`. -/
def lift {k : ℕ} (u : Fin k → Bool) (i : Fin k) : ZMod 2 := toF₂ (u i)

open Classical in
/-- A linear map over `𝔽₂` is given by its values on the unit vectors. -/
theorem apply_eq_sum_single {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : (ι → ZMod 2) →ₗ[ZMod 2] κ → ZMod 2) (u : ι → ZMod 2) (h : κ) :
    A u h = ∑ i, A (Pi.single i 1) h * u i := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ A u]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  refine congrArg (fun w => A w h * u i) (funext fun j => ?_)
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The encoding of §5 from given points of evaluation and a given basis. The judge recomputes
encoded bits, so these data are explicit in `BinaryCode.lean`; only the decoder, which the judge
never uses, is obtained from a choice. -/
theorem exists_rowCode_of_points {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ} (hk : 1 ≤ k)
    {p : Fin (2 * k) → F} (hp : Function.Injective p)
    (e : F ≃ₗ[ZMod 2] Fin (codeDegree k) → ZMod 2) :
    ∃ E : RowCode k, ∀ u h, E.enc u h = decide (encodeRow p e.toLinearMap (lift u) h = 1) := by
  classical
  let L := encodeRow (k := k) p e.toLinearMap
  have hdist {u : Fin k → ZMod 2} (hu : u ≠ 0) := card_encodeRow_le hk hp e hu
  have hker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    by_contra hne
    have h := hdist hne
    have hzero : (Finset.univ.filter fun h => L u h = 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun h _ => by rw [hu]; exact zero_ne_one
    rw [hzero, Finset.card_empty, mul_zero] at h
    have : 0 < 2 * k * 2 ^ codeDegree k := by positivity
    omega
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective hker
  refine ⟨{
    enc := fun u h => decide (L (lift u) h = 1)
    coeff := fun h i => L (Pi.single i 1) h
    enc_eq := fun u h => (toF₂_decide _).trans (apply_eq_sum_single L _ h)
    distance := fun u u' huu' => ?_
    decoder := fun i h => G (Pi.single h 1) i
    dec_eq := fun u i => ?_ }, fun u h => rfl⟩
  · have hne : lift u + lift u' ≠ 0 := by
      intro h
      refine huu' (funext fun i => toF₂_injective ?_)
      exact (CharTwo.add_eq_zero.mp (congrFun h i))
    rw [card_place]
    refine (hdist hne).trans (Nat.mul_le_mul_left 4 (Finset.card_le_card fun h hh => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have hadd : L (lift u + lift u') h = L (lift u) h + L (lift u') h := by rw [map_add]; rfl
    have h₁ : L (lift u) h + L (lift u') h = 1 := hadd.symm.trans hh
    revert h₁
    generalize L (lift u) h = a
    generalize L (lift u') h = b
    revert a b
    decide
  · have h₁ : lift u = G (L (lift u)) := (LinearMap.congr_fun hG (lift u)).symm
    refine (congrFun h₁ i).trans ((apply_eq_sum_single G _ i).trans
      (Finset.sum_congr rfl fun h _ => ?_))
    rw [toF₂_decide]

/-- The encoding of §5 for words of `k ≥ 1` bits. -/
theorem nonempty_rowCode {k : ℕ} (hk : 1 ≤ k) : Nonempty (RowCode k) := by
  classical
  let c := codeDegree k
  have hc : c ≠ 0 := Nat.one_le_iff_ne_zero.mp (codeDegree_pos hk)
  let F := GaloisField 2 c
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ c := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 c hc]
  let e : F ≃ₗ[ZMod 2] Fin c → ZMod 2 := LinearEquiv.ofFinrankEq (R := ZMod 2) F _ (by
    rw [GaloisField.finrank 2 hc, Module.finrank_fin_fun])
  obtain ⟨p⟩ : Nonempty (Fin (2 * k) ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, hF]
    exact Nat.le_pow_clog one_lt_two _)
  obtain ⟨E, -⟩ := exists_rowCode_of_points hk p.injective e
  exact ⟨E⟩

end TrulyConcurrentDebate
