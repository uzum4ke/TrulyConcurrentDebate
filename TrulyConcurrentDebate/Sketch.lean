module

public import TrulyConcurrentDebate.Binomial
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The disagreement sketch

Section 4 and Appendix C. A sketch of a word `x` at a common random seed `v` comprises a coarse
string `C_v(x)` of parities and a fine block `H_{v,a}(x)` per level `a`. The coarse strings of two
words select a level, and the decoder uses the two blocks at that level to locate and orient a
disagreement.

The paper numbers addresses from one. An address `j : Fin N` stands for the paper's `j + 1`, which
is the number that is written in its label `ι` and in the exponent of its fingerprint.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### The format of a sketch -/

/-- The format of a sketch. "From the two coarse strings one selects a level `a`. From the seed and
the two blocks at that level one recovers `(j, x_j, x'_j)`." Seeds are drawn from `V`, coarse
strings from `C` and fine blocks from `H`. There are `ℓ` levels. -/
structure Sketch (N ℓ : ℕ) (V C H : Type) where
  /-- The coarse string `C_v(x)`. -/
  coarse : V → Word N → C
  /-- The fine block `H_{v,a}(x)`. -/
  fine : V → Fin ℓ → Word N → H
  /-- The level selected from the two coarse strings. -/
  level : C → C → Fin ℓ
  /-- The decoder. It names an address and predicts the two bits, or fails. -/
  decode : V → H → H → Option (Fin N × Bool × Bool)

namespace Sketch

variable {N ℓ : ℕ} {V C H : Type}

/-- The prediction made from the sketches of two words. -/
def output (S : Sketch N ℓ V C H) (v : V) (x x' : Word N) : Option (Fin N × Bool × Bool) :=
  S.decode v (S.fine v (S.level (S.coarse v x) (S.coarse v x')) x)
    (S.fine v (S.level (S.coarse v x) (S.coarse v x')) x')

/-- The sketch recovers `(j, x_j, x'_j)` with `x_j ≠ x'_j`. -/
def Recovers (S : Sketch N ℓ V C H) (v : V) (x x' : Word N) : Prop :=
  ∃ j, x j ≠ x' j ∧ S.output v x x' = some (j, x j, x' j)

/-- A sketch whose seeds, coarse strings and fine blocks are written as bits. -/
noncomputable def encode {m c f : ℕ} [Nonempty C] [Nonempty H] (S : Sketch N ℓ V C H)
    (seed : Word m → V) (eC : C ↪ Word c) (eH : H ↪ Word f) :
    Sketch N ℓ (Word m) (Word c) (Word f) where
  coarse v x := eC (S.coarse (seed v) x)
  fine v a x := eH (S.fine (seed v) a x)
  level s s' := S.level (Function.invFun eC s) (Function.invFun eC s')
  decode v s s' := S.decode (seed v) (Function.invFun eH s) (Function.invFun eH s')

theorem recovers_encode {m c f : ℕ} [Nonempty C] [Nonempty H] (S : Sketch N ℓ V C H)
    (seed : Word m → V) (eC : C ↪ Word c) (eH : H ↪ Word f) (v : Word m) (x x' : Word N) :
    (S.encode seed eC eH).Recovers v x x' ↔ S.Recovers (seed v) x x' := by
  have hC := Function.leftInverse_invFun eC.injective
  have hH := Function.leftInverse_invFun eH.injective
  have : (S.encode seed eC eH).output v x x' = S.output (seed v) x x' := by
    simp only [output, encode, hC _, hH _]
  simp only [Recovers, this]

end Sketch

/-! ### Sums in characteristic two -/

theorem sum_add_sum_eq_symmDiff {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (h : ∀ a : M, a + a = 0) (s t : Finset ι) (f : ι → M) :
    ∑ i ∈ s, f i + ∑ i ∈ t, f i = ∑ i ∈ symmDiff s t, f i := by
  rw [← Finset.sum_inter_add_sum_sdiff s t f, ← Finset.sum_inter_add_sum_sdiff t s f,
    Finset.inter_comm t s, add_add_add_comm, h, zero_add, symmDiff_def]
  exact (Finset.sum_union disjoint_sdiff_sdiff).symm

theorem card_add_card_eq {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    s.card + t.card = (symmDiff s t).card + 2 * (s ∩ t).card := by
  have h₁ := Finset.card_inter_add_card_sdiff s t
  have h₂ := Finset.card_inter_add_card_sdiff t s
  rw [Finset.inter_comm t s] at h₂
  have h₃ : (symmDiff s t).card = (s \ t).card + (t \ s).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

/-! ### Affine maps and levels -/

section Maps

variable {F : Type} [Field F] {N ℓ : ℕ} (e : F ≃+ (Fin ℓ → ZMod 2))

/-- "Take `ι(j)` to be the `ℓ`-bit representation of `j`, viewed in `𝔽_{2^ℓ}`." The map `e` writes a
field element in the fixed binary basis. -/
def label (j : Fin N) : F := e.symm fun i => if (j.val + 1).testBit i then 1 else 0

theorem label_injective (hN : N < 2 ^ ℓ) : Function.Injective (label (N := N) e) := by
  intro j k h
  have h₁ := e.symm.injective h
  refine Fin.ext (Nat.succ_injective (Nat.eq_of_testBit_eq fun i => ?_))
  by_cases hi : i < ℓ
  · have h₂ := congrFun h₁ ⟨i, hi⟩
    simp only at h₂
    by_cases hj : (j.val + 1).testBit i <;> by_cases hk : (k.val + 1).testBit i <;>
      simp_all [Nat.succ_eq_add_one]
  · have hpow : 2 ^ ℓ ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- "At level `a ∈ [ℓ]` retain `j` if the first `a` bits of `Aι(j)+B` are zero." The map is the pair
`m = (A, B)`. -/
def Retains (m : F × F) (a : ℕ) (j : Fin N) : Prop :=
  ∀ i : Fin ℓ, i.val < a → e (m.1 * label e j + m.2) i = 0

/-- "The retained sets are nested." -/
theorem Retains.mono {m : F × F} {a a' : ℕ} {j : Fin N} (h : Retains e m a' j) (ha : a ≤ a') :
    Retains e m a j := fun i hi => h i (hi.trans_le ha)

open Classical in
/-- The members of `s` that are retained at level `a`. -/
noncomputable def retained (m : F × F) (a : ℕ) (s : Finset (Fin N)) : Finset (Fin N) :=
  s.filter fun j => Retains e m a j

theorem mem_retained {m : F × F} {a : ℕ} {s : Finset (Fin N)} {j : Fin N} :
    j ∈ retained e m a s ↔ j ∈ s ∧ Retains e m a j := by
  classical
  exact Finset.mem_filter

/-- The addresses at which a word is one. -/
def ones (x : Word N) : Finset (Fin N) := Finset.univ.filter fun j => x j = true

/-- The addresses at which two words differ. -/
def differences (x x' : Word N) : Finset (Fin N) := Finset.univ.filter fun j => x j ≠ x' j

theorem symmDiff_retained (m : F × F) (a : ℕ) (x x' : Word N) :
    symmDiff (retained e m a (ones x)) (retained e m a (ones x')) =
      retained e m a (differences x x') := by
  ext j
  simp only [Finset.mem_symmDiff, mem_retained, ones, differences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases x j <;> cases x' j <;> simp

/-! ### Pairwise independence -/

theorem expect_uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → ℝ) : expect (uniform (α × β)) g =
      expect (uniform α) fun a => expect (uniform β) fun b => g (a, b) := by
  simp only [expect_uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_div, div_div]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

open Classical in
/-- A uniform field element has its first `a` bits zero with probability `2^{−a}`. -/
theorem expect_first_bits_zero [Fintype F] {a : ℕ} (ha : a ≤ ℓ) :
    expect (uniform F) (fun y => if ∀ i : Fin ℓ, i.val < a → e y i = 0 then (1 : ℝ) else 0) =
      (1 / 2) ^ a := by
  refine (expect_uniform_equiv e.toEquiv fun w : Fin ℓ → ZMod 2 =>
    if ∀ i : Fin ℓ, i.val < a → w i = 0 then (1 : ℝ) else 0).trans ?_
  have hprod (w : Fin ℓ → ZMod 2) : (if ∀ i : Fin ℓ, i.val < a → w i = 0 then (1 : ℝ) else 0) =
      ∏ i : Fin ℓ, if i.val < a → w i = 0 then 1 else 0 := by
    simp [Finset.prod_ite_zero]
  simp only [hprod]
  rw [uniform_pi, expect_independent_prod (fun _ : Fin ℓ => uniform (ZMod 2)) fun i y =>
    if i.val < a → y = 0 then (1 : ℝ) else 0]
  have hterm (i : Fin ℓ) : expect (uniform (ZMod 2))
      (fun y => if i.val < a → y = 0 then (1 : ℝ) else 0) = if i.val < a then 1 / 2 else 1 := by
    by_cases hi : i.val < a
    · simp [hi, expect_uniform, ZMod.card]
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, Fin.card_filter_val_lt, min_eq_right ha, mul_one]

open Classical in
/-- "The indicators are pairwise independent with mean `p = 2^{−a}`": the mean. -/
theorem expect_retains [Fintype F] {a : ℕ} (ha : a ≤ ℓ) (j : Fin N) :
    expect (uniform (F × F)) (fun m => if Retains e m a j then (1 : ℝ) else 0) = (1 / 2) ^ a := by
  rw [expect_uniform_prod]
  refine (congrArg (expect _) (funext fun A => ?_)).trans (expect_const (uniform F) _)
  refine Eq.trans (congrArg (expect _) (funext fun B => ?_))
    ((expect_uniform_equiv (Equiv.addLeft (A * label e j)) fun y =>
      if ∀ i : Fin ℓ, i.val < a → e y i = 0 then (1 : ℝ) else 0).trans
        (expect_first_bits_zero e ha))
  exact if_congr Iff.rfl rfl rfl

/-- "Two distinct evaluations determine `A, B`." -/
def evaluations {s t : F} (h : s ≠ t) : F × F ≃ F × F where
  toFun m := (m.1 * s + m.2, m.1 * t + m.2)
  invFun y := ((y.1 - y.2) / (s - t), y.1 - (y.1 - y.2) / (s - t) * s)
  left_inv m := by
    have := sub_ne_zero.mpr h
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring
  right_inv y := by
    have := sub_ne_zero.mpr h
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

open Classical in
/-- "The indicators are pairwise independent with mean `p = 2^{−a}`": the product. -/
theorem expect_retains_mul [Fintype F] (hN : N < 2 ^ ℓ) {a : ℕ} (ha : a ≤ ℓ) {j k : Fin N}
    (hjk : j ≠ k) : expect (uniform (F × F)) (fun m =>
      (if Retains e m a j then (1 : ℝ) else 0) * if Retains e m a k then 1 else 0) =
        ((1 / 2) ^ a) ^ 2 := by
  let g (y : F) : ℝ := if ∀ i : Fin ℓ, i.val < a → e y i = 0 then 1 else 0
  refine Eq.trans (congrArg (expect _) (funext fun m => ?_))
    ((expect_uniform_equiv (evaluations ((label_injective e hN).ne hjk)) fun y =>
      g y.1 * g y.2).trans ?_)
  · exact congrArg₂ (· * ·) (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl)
  rw [expect_uniform_prod]
  simp only [expect_const_mul]
  have hg : expect (uniform F) g = (1 / 2) ^ a := expect_first_bits_zero e ha
  simp only [hg, mul_comm (g _), expect_const_mul, sq]

open Classical in
/-- Equation (C.1). "`Pr(X=1) ≥ 𝔼X − 𝔼[X(X−1)] = dp − d(d−1)p²`. Indeed `x − x(x−1) ≤ 𝟙{x=1}` on the
nonnegative integers." -/
theorem le_Pr_card_eq_one {Ω ι : Type*} [Finite Ω] (μ : PMF Ω) (s : Finset ι)
    (E : ι → Ω → Prop) {p : ℝ} (h₁ : ∀ i ∈ s, expect μ (fun ω => if E i ω then 1 else 0) = p)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      expect μ (fun ω => (if E i ω then 1 else 0) * if E j ω then 1 else 0) = p ^ 2) :
    s.card * p - s.card * (s.card - 1) * p ^ 2 ≤
      Pr μ {ω | (s.filter fun i => E i ω).card = 1} := by
  have hcard (ω : Ω) : ((s.filter fun i => E i ω).card : ℝ) = ∑ i ∈ s, if E i ω then 1 else 0 := by
    rw [Finset.sum_boole]
  have hmean : expect μ (fun ω => ((s.filter fun i => E i ω).card : ℝ)) = s.card * p := by
    simp only [hcard, expect_finset_sum]
    rw [Finset.sum_congr rfl h₁, Finset.sum_const, nsmul_eq_mul]
  have hsq : expect μ (fun ω => ((s.filter fun i => E i ω).card : ℝ) *
      (s.filter fun i => E i ω).card) = s.card * p + s.card * (s.card - 1) * p ^ 2 := by
    simp only [hcard, Finset.sum_mul_sum, expect_finset_sum]
    have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
        expect μ (fun ω => (if E i ω then 1 else 0) * if E j ω then 1 else 0) =
          p ^ 2 + if i = j then p - p ^ 2 else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, add_sub_cancel, ← h₁ i hi]
        exact congrArg (expect μ) (funext fun ω => by split_ifs <;> norm_num)
      · rw [h₂ i hi j hj hij, ite_eq_right hij, add_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hterm i hi)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
    ring
  have hle : expect μ (fun ω => 2 * ((s.filter fun i => E i ω).card : ℝ) -
      ((s.filter fun i => E i ω).card : ℝ) * (s.filter fun i => E i ω).card) ≤
        Pr μ {ω | (s.filter fun i => E i ω).card = 1} := by
    rw [Pr_eq_expect]
    refine expect_mono μ fun ω => ?_
    simp only [Set.mem_ofPred_eq]
    obtain h | h | h : (s.filter fun i => E i ω).card = 0 ∨ (s.filter fun i => E i ω).card = 1 ∨
        2 ≤ (s.filter fun i => E i ω).card := by omega
    · simp [h]
    · norm_num [h]
    · rw [ite_eq_right (by omega)]
      have : (2 : ℝ) ≤ (s.filter fun i => E i ω).card := by exact_mod_cast h
      nlinarith
  rw [expect_sub, expect_const_mul, hmean, hsq] at hle
  linarith

/-- "For `μ = dp`, the right side of (C.1) is at least `μ(1−μ)`." A map isolates a difference when
it retains exactly one differing address. -/
theorem le_Pr_isolates [Fintype F] (hN : N < 2 ^ ℓ) {a : ℕ} (ha : a ≤ ℓ) (s : Finset (Fin N)) :
    s.card * (1 / 2 : ℝ) ^ a * (1 - s.card * (1 / 2 : ℝ) ^ a) ≤
      Pr (uniform (F × F)) {m | (retained e m a s).card = 1} := by
  classical
  have h := le_Pr_card_eq_one (uniform (F × F)) s (fun j m => Retains e m a j)
    (fun j _ => expect_retains e ha j) fun j _ k _ hjk => expect_retains_mul e hN ha hjk
  have hpos : 0 ≤ (s.card : ℝ) * ((1 / 2 : ℝ) ^ a) ^ 2 := by positivity
  refine le_trans ?_ h
  linarith

/-- "A fixed map retains some difference there with probability at most `d2^{−a}`, by a union
bound." -/
theorem Pr_retains_some_le [Fintype F] {a : ℕ} (ha : a ≤ ℓ) (s : Finset (Fin N)) :
    Pr (uniform (F × F)) {m | 1 ≤ (retained e m a s).card} ≤ s.card * (1 / 2 : ℝ) ^ a := by
  classical
  have h : expect (uniform (F × F)) (fun m => ((retained e m a s).card : ℝ)) =
      s.card * (1 / 2 : ℝ) ^ a := by
    simp only [retained, ← Finset.sum_boole, expect_finset_sum, expect_retains e ha,
      Finset.sum_const, nsmul_eq_mul]
  rw [← h]
  exact Pr_le_expect _ (fun m => Nat.cast_nonneg _) fun m hm => Nat.one_le_cast.mpr hm

end Maps

/-! ### The coarse strings and the level -/

/-- "An eligible level is one at which the parities of the two words differ for at least `R/8`
maps." -/
def Eligible {R ℓ : ℕ} (c c' : Fin R → Fin ℓ → Bool) (a : Fin ℓ) : Prop :=
  R ≤ 8 * (Finset.univ.filter fun i => c i a ≠ c' i a).card

open Classical in
/-- "Take the largest eligible level, defaulting to level one." -/
noncomputable def selectLevel {R ℓ : ℕ} [NeZero ℓ] (c c' : Fin R → Fin ℓ → Bool) : Fin ℓ :=
  if h : (Finset.univ.filter (Eligible c c')).Nonempty then Finset.max' _ h else 0

theorem eligible_selectLevel {R ℓ : ℕ} [NeZero ℓ] {c c' : Fin R → Fin ℓ → Bool} {a : Fin ℓ}
    (h : Eligible c c' a) : a ≤ selectLevel c c' ∧ Eligible c c' (selectLevel c c') := by
  classical
  have ha : a ∈ Finset.univ.filter (Eligible c c') := by simpa using h
  have hne : (Finset.univ.filter (Eligible c c')).Nonempty := ⟨a, ha⟩
  rw [selectLevel, dite_eq_left hne]
  exact ⟨Finset.le_max' _ a ha, by simpa using Finset.max'_mem _ hne⟩

/-! ### The fine blocks and the decoder -/

section Decoder

variable {F K : Type} [Field F] [Field K] {N ℓ : ℕ} (e : F ≃+ (Fin ℓ → ZMod 2))

/-- The triple `(|I|, ⊕_{j∈I} ι(j), ∑_{j∈I} u^j)` of equation (C.2). In a binary basis the XOR of
the labels is their sum in the field. -/
noncomputable def triple (u : K) (I : Finset (Fin N)) : Fin (N + 1) × F × K :=
  (⟨I.card, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin N))⟩,
    ∑ j ∈ I, label e j, ∑ j ∈ I, u ^ (j.val + 1))

open Classical in
/-- The test on a pair of triples. "For a pair of triples require that the integer counts differ by
one and that the XOR of the two labels names a valid address `j`. Require also that the two field
sums add to `u^j`." If they pass, "the larger count identifies the word with bit one". -/
noncomputable def readPair (u : K) (t t' : Fin (N + 1) × F × K) : Option (Fin N × Bool × Bool) :=
  (Function.partialInv (label e) (t.2.1 + t'.2.1)).bind fun j =>
    if (t.1.val = t'.1.val + 1 ∨ t'.1.val = t.1.val + 1) ∧ t.2.2 + t'.2.2 = u ^ (j.val + 1) then
      some (j, decide (t'.1.val < t.1.val), decide (t.1.val < t'.1.val))
    else none

theorem readPair_eq_some (hN : N < 2 ^ ℓ) {u : K} {t t' : Fin (N + 1) × F × K}
    {o : Fin N × Bool × Bool} (h : readPair e u t t' = some o) :
    label e o.1 = t.2.1 + t'.2.1 ∧ t.2.2 + t'.2.2 = u ^ (o.1.val + 1) := by
  classical
  obtain ⟨j, hj, ho⟩ := Option.bind_eq_some_iff.mp h
  have hj' := ((label_injective e hN).isPartialInv j _).mp hj
  split_ifs at ho with hc
  obtain rfl := Option.some_injective _ ho
  exact ⟨hj', hc.2⟩

/-- "When exactly one difference is isolated these tests pass and the larger count identifies the
word with bit one." -/
theorem readPair_isolated [CharP F 2] [CharP K 2] (hN : N < 2 ^ ℓ) (u : K) {I I' : Finset (Fin N)}
    {j : Fin N} (h : symmDiff I I' = {j}) :
    readPair e u (triple e u I) (triple e u I') = some (j, decide (j ∈ I), decide (j ∈ I')) := by
  classical
  have hlabel : (triple e u I).2.1 + (triple e u I').2.1 = label e j := by
    refine (sum_add_sum_eq_symmDiff CharTwo.add_self_eq_zero I I' (label e)).trans ?_
    rw [h, Finset.sum_singleton]
  have hprint : (triple e u I).2.2 + (triple e u I').2.2 = u ^ (j.val + 1) := by
    refine (sum_add_sum_eq_symmDiff CharTwo.add_self_eq_zero I I' fun k =>
      u ^ (k.val + 1)).trans ?_
    rw [h, Finset.sum_singleton]
  have hinv : Function.partialInv (label e) (label e j) = some j :=
    ((label_injective e hN).isPartialInv j _).mpr rfl
  have hc₁ := Finset.card_inter_add_card_sdiff I I'
  have hc₂ := Finset.card_inter_add_card_sdiff I' I
  rw [Finset.inter_comm I' I] at hc₂
  have hmem (k : Fin N) : (k ∈ I ∧ k ∉ I' ∨ k ∈ I' ∧ k ∉ I) ↔ k = j := by
    rw [← Finset.mem_symmDiff, h, Finset.mem_singleton]
  have hone {A B : Finset (Fin N)} (hA : j ∈ A) (hB : j ∉ B)
      (hAB : ∀ k, (k ∈ A ∧ k ∉ B ∨ k ∈ B ∧ k ∉ A) ↔ k = j) :
      (A \ B).card = 1 ∧ (B \ A).card = 0 := by
    refine ⟨Finset.card_eq_one.mpr ⟨j, ?_⟩, Finset.card_eq_zero.mpr ?_⟩
    · ext k
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hk => (hAB k).mp (.inl hk), fun hk => hk ▸ ⟨hA, hB⟩⟩
    · refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
      rw [Finset.mem_sdiff] at hk
      exact hk.2 ((hAB k).mp (.inr hk) ▸ hA)
  rw [readPair, hlabel, hinv, hprint, Option.bind_some]
  rcases (hmem j).mpr rfl with ⟨hj, hj'⟩ | ⟨hj', hj⟩
  · obtain ⟨h₁, h₂⟩ := hone hj hj' hmem
    have hcount : (triple e u I).1.val = (triple e u I').1.val + 1 := by
      change I.card = I'.card + 1
      omega
    rw [ite_eq_left ⟨.inl hcount, rfl⟩, decide_eq_true hj, decide_eq_false hj',
      decide_eq_true (by omega), decide_eq_false (by omega)]
  · obtain ⟨h₁, h₂⟩ := hone hj' hj fun k => or_comm.trans (hmem k)
    have hcount : (triple e u I').1.val = (triple e u I).1.val + 1 := by
      change I'.card = I.card + 1
      omega
    rw [ite_eq_left ⟨.inr hcount, rfl⟩, decide_eq_true hj', decide_eq_false hj,
      decide_eq_false (by omega), decide_eq_true (by omega)]

open Polynomial in
/-- "A false pass requires a root of `∑_{k ∈ I△I'} U^k + U^j`. Unless `I△I' = {j}` this is a nonzero
polynomial of degree at most `N` in characteristic two." -/
theorem card_false_pass_le [Fintype K] [DecidableEq K] [CharP K 2] {s : Finset (Fin N)} {j : Fin N}
    (h : s ≠ {j}) :
    (Finset.univ.filter fun u : K => ∑ k ∈ s, u ^ (k.val + 1) = u ^ (j.val + 1)).card ≤ N := by
  let P : K[X] := ∑ k ∈ symmDiff s {j}, X ^ (k.val + 1)
  have hne : P ≠ 0 := by
    obtain ⟨k, hk⟩ : (symmDiff s {j}).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      exact fun h' => h (symmDiff_eq_bot.mp h')
    intro hP
    have hcoeff : P.coeff (k.val + 1) = 1 := by
      rw [finsetSum_coeff, Finset.sum_eq_single k]
      · rw [coeff_X_pow, ite_eq_left rfl]
      · intro i _ hik
        rw [coeff_X_pow, ite_eq_right fun h' => hik (Fin.ext (by omega))]
      · exact fun h' => absurd hk h'
    rw [hP, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hdeg : P.natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun k _ => by
    rw [natDegree_X_pow]
    exact k.isLt
  have hsub : (Finset.univ.filter fun u : K => ∑ k ∈ s, u ^ (k.val + 1) = u ^ (j.val + 1)) ⊆
      P.roots.toFinset := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_finsetSum]
    simp only [eval_pow, eval_X]
    rw [← sum_add_sum_eq_symmDiff CharTwo.add_self_eq_zero, hu.2, Finset.sum_singleton]
    exact CharTwo.add_self_eq_zero _
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans hdeg))

/-- The coarse string. "For each map and level, include the parity of the retained ones in
`C_v(x)`." -/
noncomputable def parities {R : ℕ} (M : Fin R → F × F) (x : Word N) (i : Fin R) (a : Fin ℓ) :
    Bool :=
  decide (Odd (retained e (M i) (a.val + 1) (ones x)).card)

/-- **The sketch of Lemma 4.1**, before its parts are written as bits. The seed consists of `R`
affine maps, "each shared across all levels", and a field element `u`. The fine blocks use "the
first `R' ≤ R` maps". The decoder uses "the first passing pair, with failure if there is none". -/
noncomputable def sketch (N : ℕ) [NeZero ℓ] {R R' : ℕ} (hR : R' ≤ R) :
    Sketch N ℓ ((Fin R → F × F) × K) (Fin R → Fin ℓ → Bool) (Fin R' → Fin (N + 1) × F × K) where
  coarse v x := parities e v.1 x
  fine v a x i := triple e v.2 (retained e (v.1 (Fin.castLE hR i)) (a.val + 1) (ones x))
  level := selectLevel
  decode v t t' := (List.finRange R').findSome? fun i => readPair e v.2 (t i) (t' i)

/-- "An isolated difference always produces a parity disagreement." More generally the parities
differ exactly when an odd number of differences is retained. -/
theorem odd_ne_odd_iff (m : F × F) (a : ℕ) (x x' : Word N) :
    decide (Odd (retained e m a (ones x)).card) ≠ decide (Odd (retained e m a (ones x')).card) ↔
      Odd (retained e m a (differences x x')).card := by
  have h := card_add_card_eq (retained e m a (ones x)) (retained e m a (ones x'))
  rw [symmDiff_retained] at h
  rw [ne_eq, decide_eq_decide, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- "Outside these two events the selected level belongs to `{a₀, a₀+1, a₀+2} ∩ [ℓ]`." The two
events are that fewer than `R/8` maps isolate a difference at `a₀`, and that at least `R/8` maps
retain a difference at `a₀ + 3 ≤ ℓ`. -/
theorem selectLevel_mem [NeZero ℓ] {R : ℕ} (M : Fin R → F × F) (x x' : Word N) {a₀ : ℕ}
    (h₁ : 1 ≤ a₀) (hℓ : a₀ ≤ ℓ)
    (hmany : R ≤ 8 * (Finset.univ.filter fun i =>
      (retained e (M i) a₀ (differences x x')).card = 1).card)
    (hfew : a₀ + 3 ≤ ℓ → 8 * (Finset.univ.filter fun i =>
      1 ≤ (retained e (M i) (a₀ + 3) (differences x x')).card).card < R) :
    a₀ ≤ (selectLevel (parities e M x) (parities e M x')).val + 1 ∧
      (selectLevel (parities e M x) (parities e M x')).val + 1 ≤ a₀ + 2 := by
  classical
  have helig : Eligible (parities e M x) (parities e M x') ⟨a₀ - 1, by omega⟩ := by
    refine hmany.trans (Nat.mul_le_mul_left 8 (Finset.card_le_card fun i hi => ?_))
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, (odd_ne_odd_iff e _ _ _ _).mpr ?_⟩
    rw [Nat.sub_add_cancel h₁, hi.2]
    exact odd_one
  obtain ⟨hle, hel⟩ := eligible_selectLevel helig
  generalize selectLevel (parities e M x) (parities e M x') = a at hle hel ⊢
  have hle' : a₀ - 1 ≤ a.val := hle
  refine ⟨by omega, ?_⟩
  by_contra! hlt
  have ha := a.isLt
  refine absurd (hfew (by omega)) (not_lt.mpr (hel.trans (Nat.mul_le_mul_left 8
    (Finset.card_le_card fun i hi => ?_))))
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ((odd_ne_odd_iff e _ _ _ _).mp hi.2).pos.trans_le (Finset.card_le_card ?_)⟩
  intro j hj
  rw [mem_retained] at hj ⊢
  exact ⟨hj.1, hj.2.mono e (by omega)⟩

/-- A false pass at one map. The labels name `j`, the retained differences are not just `j`, and the
fingerprints still agree. -/
def FalsePass (s : Finset (Fin N)) (u : K) : Prop :=
  ∃ j, label e j = ∑ k ∈ s, label e k ∧ s ≠ {j} ∧ ∑ k ∈ s, u ^ (k.val + 1) = u ^ (j.val + 1)

/-- "A union bound over the `R'` candidates gives at most `R'N/2^b`." For one candidate the bound is
`N/2^b`. The labels name at most one address, whatever the value of `u`. -/
theorem Pr_falsePass_le [Fintype K] [CharP K 2] (hN : N < 2 ^ ℓ) (s : Finset (Fin N)) :
    Pr (uniform K) {u | FalsePass e s u} ≤ N / Fintype.card K := by
  classical
  by_cases h : ∃ j, label e j = ∑ k ∈ s, label e k ∧ s ≠ {j}
  · obtain ⟨j, hj, hs⟩ := h
    have hsub : {u : K | FalsePass e s u} ⊆
        {u | ∑ k ∈ s, u ^ (k.val + 1) = u ^ (j.val + 1)} := by
      rintro u ⟨j', hj', -, hu⟩
      obtain rfl := label_injective e hN (hj'.trans hj.symm)
      exact hu
    refine (Pr_mono _ hsub).trans ?_
    rw [Pr_eq_expect, expect_uniform]
    simp only [Set.mem_ofPred_eq, Finset.sum_boole]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_false_pass_le hs)) (Nat.cast_nonneg _)
  · rw [show {u : K | FalsePass e s u} = ∅ from
      Set.eq_empty_of_forall_notMem fun u ⟨j, hj, hs, _⟩ => h ⟨j, hj, hs⟩, Pr_empty]
    positivity

/-- If some map isolates a difference at the selected level and there is no false pass, then the
decoder recovers a disagreement with its orientation. -/
theorem sketch_recovers [CharP F 2] [CharP K 2] [NeZero ℓ] (hN : N < 2 ^ ℓ) {R R' : ℕ}
    (hR : R' ≤ R) (M : Fin R → F × F) (u : K) (x x' : Word N) {a : Fin ℓ}
    (ha : a = (sketch (K := K) e N hR).level ((sketch e N hR).coarse (M, u) x)
      ((sketch e N hR).coarse (M, u) x'))
    (hiso : ∃ i : Fin R',
      (retained e (M (Fin.castLE hR i)) (a.val + 1) (differences x x')).card = 1)
    (hfalse : ∀ i : Fin R',
      ¬ FalsePass e (retained e (M (Fin.castLE hR i)) (a.val + 1) (differences x x')) u) :
    (sketch e N hR).Recovers (M, u) x x' := by
  let s (i : Fin R') := retained e (M (Fin.castLE hR i)) (a.val + 1) (differences x x')
  let t (y : Word N) (i : Fin R') : Fin (N + 1) × F × K :=
    triple e u (retained e (M (Fin.castLE hR i)) (a.val + 1) (ones y))
  have hout : (sketch e N hR).output (M, u) x x' =
      (List.finRange R').findSome? fun i => readPair e u (t x i) (t x' i) := by
    rw [Sketch.output, ← ha]
    rfl
  -- an isolated difference is read correctly
  have hread (i : Fin R') (j : Fin N) (hs : s i = {j}) :
      x j ≠ x' j ∧ readPair e u (t x i) (t x' i) = some (j, x j, x' j) := by
    have hj : j ∈ s i := hs ▸ Finset.mem_singleton_self j
    obtain ⟨hj₁, hj₂⟩ := (mem_retained e).mp hj
    have hbit (y : Word N) :
        decide (j ∈ retained e (M (Fin.castLE hR i)) (a.val + 1) (ones y)) = y j := by
      refine (decide_eq_decide.mpr ?_).trans (Bool.decide_coe (y j))
      rw [mem_retained, ones, Finset.mem_filter]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨Finset.mem_univ j, h⟩, hj₂⟩⟩
    refine ⟨(Finset.mem_filter.mp hj₁).2, ?_⟩
    have := readPair_isolated e hN u ((symmDiff_retained e _ _ x x').trans hs)
    rwa [hbit, hbit] at this
  have hsome : ((sketch e N hR).output (M, u) x x').isSome := by
    obtain ⟨i, hi⟩ := hiso
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hi
    rw [hout, List.findSome?_isSome_iff]
    exact ⟨i, List.mem_finRange i, by rw [(hread i j hj).2]; rfl⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some (hout.symm.trans ho)
  obtain ⟨hlabel, hprint⟩ := readPair_eq_some e hN hi
  have hs : s i = {o.1} := by
    by_contra hne
    refine hfalse i ⟨o.1, ?_, hne, ?_⟩
    · rw [hlabel, ← symmDiff_retained]
      exact sum_add_sum_eq_symmDiff CharTwo.add_self_eq_zero
        (retained e (M (Fin.castLE hR i)) (a.val + 1) (ones x))
        (retained e (M (Fin.castLE hR i)) (a.val + 1) (ones x')) (label e)
    · rw [← hprint, ← symmDiff_retained]
      exact (sum_add_sum_eq_symmDiff CharTwo.add_self_eq_zero
        (retained e (M (Fin.castLE hR i)) (a.val + 1) (ones x))
        (retained e (M (Fin.castLE hR i)) (a.val + 1) (ones x')) fun k => u ^ (k.val + 1)).symm
  obtain ⟨hne, hval⟩ := hread i o.1 hs
  exact ⟨o.1, hne, ho.trans (hi.symm.trans hval)⟩

end Decoder

/-! ### The failure probability -/

section Failure

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] {N ℓ : ℕ}
  (e : F ≃+ (Fin ℓ → ZMod 2))

/-- "The probability that some level in `I` has no isolation among these maps is at most
`3(241/256)^{R'}`." For one level the bound is `(1−q)^{R'}`, where `q` bounds the isolation
probability from below. -/
theorem Pr_no_isolation_le {X : Type*} [Finite X] (μ : PMF X) (J : X → Prop) {q : ℝ}
    (hq : q ≤ Pr μ {x | J x}) {R R' : ℕ} (hR : R' ≤ R) :
    Pr (independent fun _ : Fin R => μ) {v | ∀ i : Fin R', ¬ J (v (Fin.castLE hR i))} ≤
      (1 - q) ^ R' := by
  classical
  have hset (v : Fin R → X) : (if v ∈ {v | ∀ i : Fin R', ¬ J (v (Fin.castLE hR i))} then (1 : ℝ)
      else 0) = ∏ i : Fin R, if i.val < R' → ¬ J (v i) then 1 else 0 := by
    have hiff : (∀ i : Fin R', ¬ J (v (Fin.castLE hR i))) ↔ ∀ i : Fin R, i.val < R' → ¬ J (v i) :=
      ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h (Fin.castLE hR i) i.isLt⟩
    simp only [Set.mem_ofPred_eq, hiff]
    simp [Finset.prod_ite_zero]
  rw [Pr_eq_expect]
  simp only [hset]
  rw [expect_independent_prod (fun _ : Fin R => μ) fun i x =>
    if i.val < R' → ¬ J x then (1 : ℝ) else 0]
  have hterm (i : Fin R) : expect μ (fun x => if i.val < R' → ¬ J x then (1 : ℝ) else 0) =
      if i.val < R' then 1 - Pr μ {x | J x} else 1 := by
    by_cases hi : i.val < R'
    · simp only [hi, forall_const, ite_true]
      rw [← Pr_compl, Pr_eq_expect]
      rfl
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, Fin.card_filter_val_lt, min_eq_right hR, mul_one]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (Pr_le_one _ _)) (by linarith) _

/-- "Put `a₀ = ⌈log(2d)⌉` for `d ≥ 1`. Then `1/4 < d2^{−a₀} ≤ 1/2`." Here `a₀ = q + 1` and
`t = d2^{−q}`, so that `d2^{−(q+i)} = t2^{−i}`. -/
theorem exists_critical_level {d : ℕ} (hd : 1 ≤ d) (hℓ : 2 * d ≤ 2 ^ ℓ) :
    ∃ (q : ℕ) (t : ℝ), Nat.clog 2 (2 * d) = q + 1 ∧ q + 1 ≤ ℓ ∧ 1 / 2 < t ∧ t ≤ 1 ∧
      ∀ i : ℕ, (d : ℝ) * (1 / 2) ^ (q + i) = t * (1 / 2) ^ i := by
  obtain ⟨q, hq⟩ : ∃ q, Nat.clog 2 (2 * d) = q + 1 :=
    ⟨Nat.clog 2 (2 * d) - 1, (Nat.sub_add_cancel (Nat.clog_pos one_lt_two (by omega))).symm⟩
  have hupper : 2 * d ≤ 2 ^ (q + 1) := hq ▸ Nat.le_pow_clog one_lt_two _
  have hlower : 2 ^ q < 2 * d := by
    have := Nat.pow_pred_clog_lt_self 2 (x := 2 * d) (by omega)
    rwa [hq, Nat.pred_succ] at this
  have hpow : (0 : ℝ) < 2 ^ q := by positivity
  refine ⟨q, d * (1 / 2) ^ q, hq, hq ▸ Nat.clog_le_of_le_pow hℓ, ?_, ?_, fun i => by
    rw [pow_add]; ring⟩
  · rw [one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hpow]
    have : ((2 ^ q : ℕ) : ℝ) < (2 * d : ℕ) := Nat.cast_lt.mpr hlower
    push_cast at this
    linarith
  · rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one hpow]
    have : d ≤ 2 ^ q := by rw [pow_succ] at hupper; omega
    exact_mod_cast this

/-- "The probability that `a₀` is ineligible." A map isolates a difference at `a₀` with probability
at least `3/16`. -/
theorem Pr_ineligible_le (hN : N < 2 ^ ℓ) {a : ℕ} (ha : a ≤ ℓ) {s : Finset (Fin N)}
    (h₁ : 1 / 4 ≤ (s.card : ℝ) * (1 / 2) ^ a) (h₂ : (s.card : ℝ) * (1 / 2) ^ a ≤ 1 / 2) (R : ℕ) :
    Pr (independent fun _ : Fin R => uniform (F × F))
      {M | 8 * (Finset.univ.filter fun i => (retained e (M i) a s).card = 1).card < R} ≤
        lowerTail R (3 / 16) (by norm_num) (by norm_num) := by
  classical
  have hiso : 3 / 16 ≤ Pr (uniform (F × F)) {m | (retained e m a s).card = 1} := by
    refine le_trans ?_ (le_Pr_isolates e hN ha s)
    nlinarith
  have h := Pr_count (uniform (F × F)) (fun m => (retained e m a s).card = 1) R fun k => 8 * k < R
  refine le_trans (le_of_eq ?_) (lowerTail_anti _ _ (Pr_nonneg _ _) (Pr_le_one _ _) hiso)
  refine Eq.trans ?_ h
  congr!

/-- "A fixed map retains some difference there with probability at most `d2^{−a₀−3} ≤ 1/16`." -/
theorem Pr_overshoot_le {a : ℕ} (ha : a ≤ ℓ) {s : Finset (Fin N)}
    (h : (s.card : ℝ) * (1 / 2) ^ a ≤ 1 / 16) (R : ℕ) :
    Pr (independent fun _ : Fin R => uniform (F × F))
      {M | R ≤ 8 * (Finset.univ.filter fun i => 1 ≤ (retained e (M i) a s).card).card} ≤
        upperTail R (1 / 16) (by norm_num) (by norm_num) := by
  classical
  have hsome := (Pr_retains_some_le e ha s).trans h
  have h := Pr_count (uniform (F × F)) (fun m => 1 ≤ (retained e m a s).card) R fun k => R ≤ 8 * k
  refine le_trans (le_of_eq ?_) (upperTail_mono (Pr_nonneg _ _) (Pr_le_one _ _) _ _ hsome)
  refine Eq.trans ?_ h
  congr!

/-- The maps fail when `a₀` is ineligible, when some level above `a₀ + 2` can be eligible, or when
some level of `{a₀, a₀+1, a₀+2} ∩ [ℓ]` has no isolation among the first `R'` maps. -/
def BadMaps {R R' : ℕ} (hR : R' ≤ R) (a₀ : ℕ) (s : Finset (Fin N)) : Set (Fin R → F × F) :=
  {M | 8 * (Finset.univ.filter fun i => (retained e (M i) a₀ s).card = 1).card < R} ∪
    {M | a₀ + 3 ≤ ℓ ∧
      R ≤ 8 * (Finset.univ.filter fun i => 1 ≤ (retained e (M i) (a₀ + 3) s).card).card} ∪
    {M | ∃ i ∈ Finset.range 3, M ∈ {M | a₀ + i ≤ ℓ ∧
      ∀ k : Fin R', ¬ (retained e (M (Fin.castLE hR k)) (a₀ + i) s).card = 1}}

/-- "This simultaneous bound precedes the choice of a level and requires no independence between the
coarse and fine strings." -/
theorem Pr_badMaps_le (hN : N < 2 ^ ℓ) {R R' : ℕ} (hR : R' ≤ R) {s : Finset (Fin N)}
    (hs : 1 ≤ s.card) (hℓ : 2 * s.card ≤ 2 ^ ℓ) :
    Pr (independent fun _ : Fin R => uniform (F × F))
      (BadMaps e hR (Nat.clog 2 (2 * s.card)) s) ≤
        lowerTail R (3 / 16) (by norm_num) (by norm_num) +
          upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' := by
  obtain ⟨q, t, hq, hqℓ, ht₂, ht₁, hμ⟩ := exists_critical_level (ℓ := ℓ) hs hℓ
  rw [hq]
  refine (Pr_union_le _ _ _).trans (add_le_add ((Pr_union_le _ _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine Pr_ineligible_le e hN hqℓ ?_ ?_ R <;> rw [hμ 1] <;> linarith
  · by_cases hℓ₃ : q + 1 + 3 ≤ ℓ
    · refine le_trans (Pr_mono _ ?_) (Pr_overshoot_le e hℓ₃ (s := s) ?_ R)
      · exact fun M hM => hM.2
      rw [add_assoc, hμ (1 + 3)]
      norm_num
      linarith
    · refine le_trans (Pr_mono _ (t := ∅) fun M hM => hℓ₃ hM.1) ?_
      rw [Pr_empty]
      exact Pr_nonneg _ _
  · refine (Pr_exists_le _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((241 / 256 : ℝ) ^ R') fun i hi => ?_).trans ?_
    · have hi₃ : i < 3 := Finset.mem_range.mp hi
      by_cases haℓ : q + 1 + i ≤ ℓ
      · have hiso : 15 / 256 ≤
            Pr (uniform (F × F)) {m | (retained e m (q + 1 + i) s).card = 1} := by
          refine le_trans ?_ (le_Pr_isolates e hN haℓ s)
          rw [add_assoc, hμ (1 + i)]
          interval_cases i <;> norm_num <;> nlinarith
        refine le_trans (Pr_mono _ ?_) ((Pr_no_isolation_le _
          (fun m => (retained e m (q + 1 + i) s).card = 1) hiso hR).trans_eq (by norm_num))
        exact fun M hM => hM.2
      · refine le_trans (Pr_mono _ (t := ∅) fun M hM => haℓ hM.1) ?_
        rw [Pr_empty]
        positivity
    · rw [nsmul_eq_mul, Finset.card_range]
      norm_num

omit [Fintype F] in
/-- Once the maps are good, only a false pass can make the decoder fail. "Conditional on the maps
and the chosen level", this has probability at most `R'N/2^b`. -/
theorem Pr_not_recovers_le_of_good [CharP F 2] [CharP K 2] [NeZero ℓ] (hN : N < 2 ^ ℓ) {R R' : ℕ}
    (hR : R' ≤ R) {x x' : Word N} {a₀ : ℕ} (h₁ : 1 ≤ a₀) (hℓ : a₀ ≤ ℓ) {M : Fin R → F × F}
    (hM : M ∉ BadMaps e hR a₀ (differences x x')) :
    Pr (uniform K) {u | ¬ (sketch e N hR).Recovers (M, u) x x'} ≤ R' * N / Fintype.card K := by
  simp only [BadMaps, Set.mem_union, not_or] at hM
  obtain ⟨⟨hM₁, hM₂⟩, hM₃⟩ := hM
  obtain ⟨a, ha⟩ : ∃ a, a = selectLevel (parities e M x) (parities e M x') := ⟨_, rfl⟩
  have hmem := selectLevel_mem e M x x' h₁ hℓ (not_lt.mp hM₁)
    fun h => not_le.mp fun h' => hM₂ ⟨h, h'⟩
  rw [← ha] at hmem
  have hisolated : ∃ i : Fin R',
      (retained e (M (Fin.castLE hR i)) (a.val + 1) (differences x x')).card = 1 := by
    by_contra! hnone
    refine hM₃ ⟨a.val + 1 - a₀, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · have := a.isLt
      omega
    · rw [show a₀ + (a.val + 1 - a₀) = a.val + 1 by omega]
      exact hnone
  let s (i : Fin R') := retained e (M (Fin.castLE hR i)) (a.val + 1) (differences x x')
  have hsub : {u : K | ¬ (sketch e N hR).Recovers (M, u) x x'} ⊆
      {u | ∃ i ∈ (Finset.univ : Finset (Fin R')), u ∈ {u | FalsePass e (s i) u}} := by
    intro u hu
    by_contra hnone
    exact hu (sketch_recovers e hN hR M u x x' ha hisolated fun i hi =>
      hnone ⟨i, Finset.mem_univ i, hi⟩)
  refine (Pr_mono _ hsub).trans ((Pr_exists_le _ _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Pr_falsePass_le e hN (s i)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- The four error bounds of Appendix C, with the binomial tails of Example C.1 in place of
Hoeffding's inequality. For fixed `x ≠ x'` the sketch fails to recover a disagreement with
probability at most
`Pr[Bin(R,3/16) < R/8] + Pr[Bin(R,1/16) ≥ R/8] + 3(241/256)^{R'} + R'N/2^b`. -/
theorem Pr_not_recovers_le [CharP F 2] [CharP K 2] [NeZero ℓ] (hN : 2 * N ≤ 2 ^ ℓ) {R R' : ℕ}
    (hR : R' ≤ R) {x x' : Word N} (hx : x ≠ x') :
    Pr (uniform ((Fin R → F × F) × K)) {v | ¬ (sketch e N hR).Recovers v x x'} ≤
      lowerTail R (3 / 16) (by norm_num) (by norm_num) +
        upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
          R' * N / Fintype.card K := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ x' j := Function.ne_iff.mp hx
  have hd₁ : 1 ≤ (differences x x').card := Finset.card_pos.mpr ⟨j₀, by
    rw [differences, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hj₀⟩⟩
  have hdN : (differences x x').card ≤ N :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hN₁ : N < 2 ^ ℓ := by omega
  have hbad := Pr_badMaps_le e hN₁ hR hd₁ (by omega)
  have hgood := fun M => Pr_not_recovers_le_of_good (K := K) e hN₁ hR (x := x) (x' := x')
    (a₀ := Nat.clog 2 (2 * (differences x x').card)) (Nat.clog_pos one_lt_two (by omega))
    (Nat.clog_le_of_le_pow (by omega)) (M := M)
  generalize BadMaps e hR _ (differences x x') = Bad at hbad hgood
  have hfubini : Pr (uniform ((Fin R → F × F) × K)) {v | ¬ (sketch e N hR).Recovers v x x'} =
      expect (independent fun _ : Fin R => uniform (F × F)) fun M =>
        Pr (uniform K) {u | ¬ (sketch e N hR).Recovers (M, u) x x'} := by
    rw [Pr_eq_expect, expect_uniform_prod, uniform_pi]
    refine congrArg (expect _) (funext fun M => ?_)
    rw [Pr_eq_expect]
    rfl
  have hpos : (0 : ℝ) ≤ R' * N / Fintype.card K := by positivity
  have hpoint (M : Fin R → F × F) :
      Pr (uniform K) {u | ¬ (sketch e N hR).Recovers (M, u) x x'} ≤
        (if M ∈ Bad then 1 else 0) + R' * N / Fintype.card K := by
    by_cases hM : M ∈ Bad
    · rw [ite_eq_left hM]
      exact (Pr_le_one _ _).trans (le_add_of_nonneg_right hpos)
    · rw [ite_eq_right hM, zero_add]
      exact hgood M hM
  rw [hfubini]
  refine (expect_mono _ hpoint).trans ?_
  rw [expect_add, expect_const, ← Pr_eq_expect]
  exact add_le_add_left hbad _

end Failure

/-! ### Lemma 4.1 -/

/-- The success probability of the sketch does not depend on how its seeds, coarse strings and fine
blocks are written as bits. -/
theorem le_Pr_recovers_encode {F K : Type} [Field F] [Field K] [Finite F] [Fintype K] [CharP F 2]
    [CharP K 2] {N ℓ : ℕ} [NeZero ℓ] (e : F ≃+ (Fin ℓ → ZMod 2)) (hN : 2 * N ≤ 2 ^ ℓ) {R R' : ℕ}
    (hR : R' ≤ R) {m c f : ℕ} (seed : Word m ≃ (Fin R → F × F) × K)
    (eC : (Fin R → Fin ℓ → Bool) ↪ Word c) (eH : (Fin R' → Fin (N + 1) × F × K) ↪ Word f)
    {x x' : Word N} (hx : x ≠ x') :
    1 - (lowerTail R (3 / 16) (by norm_num) (by norm_num) +
      upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
        R' * N / Fintype.card K) ≤
      Pr (uniform (Word m)) {v | ((sketch e N hR).encode seed eC eH).Recovers v x x'} := by
  classical
  let := Fintype.ofFinite F
  have hfail := Pr_not_recovers_le (K := K) e hN hR hx
  have hset : {v | ((sketch (K := K) e N hR).encode seed eC eH).Recovers v x x'} =
      seed ⁻¹' {v | (sketch (K := K) e N hR).Recovers v x x'} :=
    Set.ext fun v => Sketch.recovers_encode _ _ _ _ _ _ _
  have huniform : Pr (uniform (Word m))
      {v | ((sketch (K := K) e N hR).encode seed eC eH).Recovers v x x'} =
        Pr (uniform ((Fin R → F × F) × K)) {v | (sketch (K := K) e N hR).Recovers v x x'} := by
    rw [hset, Pr_eq_expect, Pr_eq_expect]
    exact expect_uniform_equiv seed fun v =>
      if v ∈ {v | (sketch (K := K) e N hR).Recovers v x x'} then (1 : ℝ) else 0
  have hcompl := Pr_compl (uniform ((Fin R → F × F) × K))
    {v | (sketch (K := K) e N hR).Recovers v x x'}
  rw [show {v | (sketch (K := K) e N hR).Recovers v x x'}ᶜ =
    {v | ¬ (sketch (K := K) e N hR).Recovers v x x'} from rfl] at hcompl
  rw [huniform]
  linarith

/-- "Count the random bits and the reports." With `R` maps, of which `R'` are used in the fine
blocks, and fingerprints in `𝔽_{2^b}`, the seed has `2ℓR + b` bits, the coarse string `Rℓ` bits, and
each fine block `R'` triples whose "three entries use, respectively, `⌈log(N+1)⌉, ℓ, b` bits". -/
theorem exists_sketch {N ℓ R R' b k : ℕ} (hN : 2 * N ≤ 2 ^ ℓ) (hℓ : 1 ≤ ℓ) (hb : 1 ≤ b)
    (hR : R' ≤ R) (hk : N + 1 ≤ 2 ^ k) :
    ∃ S : Sketch N ℓ (Word (2 * ℓ * R + b)) (Word (R * ℓ)) (Word (R' * (k + ℓ + b))),
      ∀ x x' : Word N, x ≠ x' →
        1 - (lowerTail R (3 / 16) (by norm_num) (by norm_num) +
          upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
            R' * N / 2 ^ b) ≤ Pr (uniform (Word (2 * ℓ * R + b))) {v | S.Recovers v x x'} := by
  classical
  have : NeZero ℓ := ⟨by omega⟩
  let F := GaloisField 2 ℓ
  let K := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card F = 2 ^ ℓ := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 ℓ (by omega)]
  have hK : Fintype.card K = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 b (by omega)]
  let e : F ≃+ (Fin ℓ → ZMod 2) := (LinearEquiv.ofFinrankEq (R := ZMod 2) F (Fin ℓ → ZMod 2) (by
    rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])).toAddEquiv
  have hseed : Fintype.card (Word (2 * ℓ * R + b)) = Fintype.card ((Fin R → F × F) × K) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF, hK]
    ring
  have hcoarse : Fintype.card (Fin R → Fin ℓ → Bool) ≤ Fintype.card (Word (R * ℓ)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, mul_comm]
  have hfine : Fintype.card (Fin R' → Fin (N + 1) × F × K) ≤
      Fintype.card (Word (R' * (k + ℓ + b))) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF, hK]
    rw [mul_comm R', pow_mul, pow_add, pow_add, mul_assoc]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) _
  obtain ⟨eC⟩ := Function.Embedding.nonempty_of_card_le hcoarse
  obtain ⟨eH⟩ := Function.Embedding.nonempty_of_card_le hfine
  refine ⟨(sketch (K := K) e N hR).encode (Fintype.equivOfCardEq hseed) eC eH, fun x x' hx => ?_⟩
  have h := le_Pr_recovers_encode (K := K) e hN hR (Fintype.equivOfCardEq hseed) eC eH hx
  rw [hK] at h
  push_cast at h
  exact h

/-- The choice of parameters in Appendix C. The four errors add up to at most `η`, and the seed, the
coarse string and the fine blocks have `O_η(ℓ)` bits. -/
theorem exists_sketch_parameters {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ R R' b : ℕ, R' ≤ R ∧ 1 ≤ R' ∧ 1 ≤ b ∧
      2 * Nat.clog 2 (2 * N) * R + b ≤ K * Nat.clog 2 (2 * N) ∧
        R * Nat.clog 2 (2 * N) ≤ K * Nat.clog 2 (2 * N) ∧
          R' * (Nat.clog 2 (N + 1) + Nat.clog 2 (2 * N) + b) ≤ K * Nat.clog 2 (2 * N) ∧
            lowerTail R (3 / 16) (by norm_num) (by norm_num) +
              upperTail R (1 / 16) (by norm_num) (by norm_num) + 3 * (241 / 256) ^ R' +
                (R' : ℝ) * N / 2 ^ b ≤ η := by
  obtain ⟨R', hR'⟩ : ∃ R', R' = ⌈256 / 15 * Real.log (12 / η)⌉₊ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max R' ⌈128 * Real.log (4 / η)⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈Real.logb 2 (2 * R' / η)⌉₊ := ⟨_, rfl⟩
  have hlog₁₂ : 0 < Real.log (12 / η) := Real.log_pos (by rw [lt_div_iff₀ h₀]; linarith)
  have hR'₁ : 1 ≤ R' := hR' ▸ Nat.ceil_pos.mpr (by positivity)
  have hR'₀ : (1 : ℝ) ≤ R' := Nat.one_le_cast.mpr hR'₁
  refine ⟨2 * R + 1 + k + R' * (3 + k), fun N hN => ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.clog 2 (2 * N) := ⟨_, rfl⟩
  have hN₀ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNℓ : 2 * N ≤ 2 ^ ℓ := hℓ ▸ Nat.le_pow_clog one_lt_two _
  have hℓ₁ : 1 ≤ ℓ := hℓ ▸ Nat.clog_pos one_lt_two (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = ⌈Real.logb 2 (4 * N * R' / η)⌉₊ := ⟨_, rfl⟩
  have harg : 1 < 4 * N * R' / η := by
    rw [lt_div_iff₀ h₀]
    nlinarith
  have hb₁ : 1 ≤ b := hb ▸ Nat.ceil_pos.mpr (Real.logb_pos one_lt_two harg)
  have h2b : 4 * N * R' / η ≤ 2 ^ b := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith), hb]
    exact Nat.le_ceil _
  have hbℓ : b ≤ ℓ + k := by
    rw [hb]
    refine Nat.ceil_le.mpr ?_
    rw [show 4 * N * R' / η = 2 * N * (2 * R' / η) by ring, Real.logb_mul (by positivity)
      (by positivity)]
    push_cast
    refine add_le_add ?_ (hk ▸ Nat.le_ceil _)
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
    exact_mod_cast hNℓ
  have hcount : Nat.clog 2 (N + 1) ≤ ℓ := hℓ ▸ Nat.clog_mono_right 2 (by omega)
  have hkℓ : k ≤ k * ℓ := Nat.le_mul_of_pos_right k hℓ₁
  rw [← hℓ]
  refine ⟨R, R', b, hR ▸ le_max_left _ _, hR'₁, hb₁, ?_, ?_, ?_, ?_⟩
  · calc 2 * ℓ * R + b ≤ 2 * ℓ * R + (ℓ + k * ℓ) := by omega
      _ = (2 * R + 1 + k) * ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right ℓ (Nat.le_add_right _ _)
  · exact Nat.mul_le_mul_right ℓ (by omega)
  · calc R' * (Nat.clog 2 (N + 1) + ℓ + b) ≤ R' * (3 * ℓ + k * ℓ) :=
          Nat.mul_le_mul_left R' (by omega)
      _ = R' * (3 + k) * ℓ := by ring
      _ ≤ _ := Nat.mul_le_mul_right ℓ (Nat.le_add_left _ _)
  -- "Each of the three error bounds is then at most `η/4`."
  · have hexp : Real.exp (-(R / 128)) ≤ η / 4 := by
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
    have hprint : (R' : ℝ) * N / 2 ^ b ≤ η / 4 := by
      rw [div_le_iff₀ h₀] at h2b
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [lowerTail_le_exp (r := R), upperTail_le_exp (r := R)]

/-- **Lemma 4.1** (finding and orienting a disagreement). "Fix `0 < η < 1/2` and put
`ℓ = ⌈log(2N)⌉`. The levels are `a ∈ [ℓ]`." There are a seed length `m = O_η(ℓ)` and, for each seed,
a map from words to a coarse string and equal-length fine blocks. "Each of these `ℓ + 1` strings has
`O_η(ℓ)` bits. For every fixed `x ≠ x'` a uniform common seed has the following property with
probability at least `1 − η`. From the two coarse strings one selects a level `a`. From the seed and
the two blocks at that level one recovers `(j, x_j, x'_j)` with `x_j ≠ x'_j`." -/
theorem finding_a_disagreement {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1 / 2) : ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
    ∃ m c f : ℕ, m ≤ K * Nat.clog 2 (2 * N) ∧ c ≤ K * Nat.clog 2 (2 * N) ∧
      f ≤ K * Nat.clog 2 (2 * N) ∧
        ∃ S : Sketch N (Nat.clog 2 (2 * N)) (Word m) (Word c) (Word f), ∀ x x' : Word N, x ≠ x' →
          1 - η ≤ Pr (uniform (Word m)) {v | S.Recovers v x x'} := by
  obtain ⟨K, hK⟩ := exists_sketch_parameters h₀ h₁
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨R, R', b, hR, -, hb, hseed, hcoarse, hfine, herr⟩ := hK N hN
  obtain ⟨S, hS⟩ := exists_sketch (k := Nat.clog 2 (N + 1)) (Nat.le_pow_clog one_lt_two _)
    (Nat.clog_pos one_lt_two (by omega)) hb hR (Nat.le_pow_clog one_lt_two _)
  exact ⟨_, _, _, hseed, hcoarse, hfine, S, fun x x' hx => le_trans (by linarith) (hS x x' hx)⟩

end TrulyConcurrentDebate
