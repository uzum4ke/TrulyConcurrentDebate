module

public import TrulyConcurrentDebate.Circuit
public import TrulyConcurrentDebate.Tasks
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Arithmetic in logarithmic depth

The circuits in the proof of Proposition 8.4, in the basis of binary AND and OR gates above
literals and constants. Parity is a balanced tree. To compare a sum of `N` bits with a threshold,
summands are replaced by two words with the same sum, the bitwise parity and the bitwise majority
shifted one place. The last two words are added by a ripple adder and compared with the threshold.

The paper reduces all disjoint triples of summands at once. Here the summands are halved
repeatedly, and the two words from each half are merged by two such steps. The depth is still
logarithmic.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-- The function `g` has a formula of depth at most `d`. -/
def HasDepth (d : ℕ) (g : Word N → Bool) : Prop :=
  ∃ φ : Formula N, φ.depth ≤ d ∧ ∀ z, φ.eval z = g z

namespace HasDepth

variable {d e : ℕ} {f g h : Word N → Bool}

theorem mono (hg : HasDepth d g) (hde : d ≤ e) : HasDepth e g := by
  obtain ⟨φ, hφ, h⟩ := hg
  exact ⟨φ, hφ.trans hde, h⟩

theorem congr (hg : HasDepth d g) (hgh : ∀ z, g z = h z) : HasDepth d h := by
  obtain ⟨φ, hφ, h⟩ := hg
  exact ⟨φ, hφ, fun z => (h z).trans (hgh z)⟩

theorem const (b : Bool) : HasDepth (N := N) d fun _ => b := ⟨.const b, Nat.zero_le _, fun _ => rfl⟩

theorem lit (j : Fin N) (c : Bool) : HasDepth d fun z => xor (z j) c :=
  ⟨.lit j !c, Nat.zero_le _, fun z => by simp only [Formula.eval]; cases z j <;> cases c <;> rfl⟩

theorem not (hg : HasDepth d g) : HasDepth d fun z => !g z := by
  obtain ⟨φ, hφ, h⟩ := hg
  exact ⟨φ.neg, φ.depth_neg.trans_le hφ, fun z => by rw [φ.eval_neg, h]⟩

theorem and (hg : HasDepth d g) (hh : HasDepth d h) : HasDepth (d + 1) fun z => g z && h z := by
  obtain ⟨φ, hφ, h₁⟩ := hg
  obtain ⟨ψ, hψ, h₂⟩ := hh
  exact ⟨.and φ ψ, Nat.succ_le_succ (max_le hφ hψ), fun z => by rw [Formula.eval, h₁, h₂]⟩

theorem or (hg : HasDepth d g) (hh : HasDepth d h) : HasDepth (d + 1) fun z => g z || h z := by
  obtain ⟨φ, hφ, h₁⟩ := hg
  obtain ⟨ψ, hψ, h₂⟩ := hh
  exact ⟨.or φ ψ, Nat.succ_le_succ (max_le hφ hψ), fun z => by rw [Formula.eval, h₁, h₂]⟩

theorem xor (hg : HasDepth d g) (hh : HasDepth d h) :
    HasDepth (d + 2) fun z => Bool.xor (g z) (h z) :=
  ((hg.and hh.not).or (hg.not.and hh)).congr fun z => by cases g z <;> cases h z <;> rfl

theorem atLeastTwo (hf : HasDepth d f) (hg : HasDepth d g) (hh : HasDepth d h) :
    HasDepth (d + 3) fun z => Bool.atLeastTwo (f z) (g z) (h z) :=
  (((hf.and hg).mono (Nat.le_succ _)).or ((hh.mono (Nat.le_succ _)).and (hf.or hg))).congr
    fun z => by cases f z <;> cases g z <;> cases h z <;> rfl

end HasDepth

/-! ### Balanced trees -/

theorem exists_halves {ι : Type*} [DecidableEq ι] {k : ℕ} {s : Finset ι}
    (hs : s.card ≤ 2 ^ (k + 1)) :
    ∃ t u, Disjoint t u ∧ t ∪ u = s ∧ t.card ≤ 2 ^ k ∧ u.card ≤ 2 ^ k := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show min s.card (2 ^ k) ≤ s.card by simp)
  refine ⟨t, s \ t, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hts, by omega, ?_⟩
  rw [Finset.card_sdiff_of_subset hts, ht]
  rw [pow_succ] at hs
  omega

section Trees

variable {ι : Type*} {d : ℕ}

/-- "A balanced XOR tree." -/
theorem hasDepth_fold_xor (ℓ : ι → Word N → Bool) (hℓ : ∀ j, HasDepth d (ℓ j)) : (k : ℕ) →
    (s : Finset ι) → s.card ≤ 2 ^ k →
      HasDepth (d + 2 * k) fun z => s.fold Bool.xor false fun j => ℓ j z
  | 0, s, hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact .const false
    · have : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun i hi => Finset.card_le_one.mp hs i hi j hj⟩
      subst this
      exact (hℓ j).congr fun z => by simp
  | k + 1, s, hs => by
    classical
    obtain ⟨t, u, hd, rfl, ht, hu⟩ := exists_halves hs
    refine (((hasDepth_fold_xor ℓ hℓ k t ht).xor (hasDepth_fold_xor ℓ hℓ k u hu)).congr
      fun z => ?_).mono (by omega)
    have := Finset.fold_disjUnion (op := Bool.xor) (f := fun j => ℓ j z) (b₁ := false)
      (b₂ := false) hd
    rw [Finset.disjUnion_eq_union] at this
    exact this.symm

/-- "Joining the results by a balanced OR." -/
theorem hasDepth_exists (ℓ : ι → Word N → Bool) (hℓ : ∀ j, HasDepth d (ℓ j)) : (k : ℕ) →
    (s : Finset ι) → s.card ≤ 2 ^ k →
      HasDepth (d + k) fun z => decide (∃ j ∈ s, ℓ j z = true)
  | 0, s, hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (HasDepth.const false).congr fun z => by simp
    · have : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun i hi => Finset.card_le_one.mp hs i hi j hj⟩
      subst this
      exact (hℓ j).congr fun z => by simp
  | k + 1, s, hs => by
    classical
    obtain ⟨t, u, hd, rfl, ht, hu⟩ := exists_halves hs
    refine ((hasDepth_exists ℓ hℓ k t ht).or (hasDepth_exists ℓ hℓ k u hu)).congr fun z => ?_
    rw [← Bool.decide_or]
    exact decide_eq_decide.mpr (by simp only [Finset.mem_union, or_and_right, exists_or])

end Trees

/-! ### Numbers written in binary -/

/-- The bitwise parity and the bitwise majority shifted one place have the same sum as three
numbers. -/
theorem carry_save (a b c : ℕ) :
    (a ^^^ b ^^^ c) + 2 * ((a &&& b) ||| (c &&& (a ||| b))) = a + b + c := by
  suffices H : ∀ n a b c : ℕ, a < 2 ^ n → b < 2 ^ n → c < 2 ^ n →
      (a ^^^ b ^^^ c) + 2 * ((a &&& b) ||| (c &&& (a ||| b))) = a + b + c by
    have hlt (x : ℕ) (hx : x ≤ a + b + c) : x < 2 ^ (a + b + c) :=
      hx.trans_lt Nat.lt_two_pow_self
    exact H _ a b c (hlt a (by omega)) (hlt b (by omega)) (hlt c (by omega))
  intro n
  induction n with
  | zero =>
    intro a b c ha hb hc
    simp only [pow_zero, Nat.lt_one_iff] at ha hb hc
    subst ha hb hc
    rfl
  | succ n ih =>
    intro a b c ha hb hc
    obtain ⟨a₀, a, rfl⟩ : ∃ x y, a = Nat.bit x y := ⟨_, _, (Nat.bit_bodd_div2 a).symm⟩
    obtain ⟨b₀, b, rfl⟩ : ∃ x y, b = Nat.bit x y := ⟨_, _, (Nat.bit_bodd_div2 b).symm⟩
    obtain ⟨c₀, c, rfl⟩ : ∃ x y, c = Nat.bit x y := ⟨_, _, (Nat.bit_bodd_div2 c).symm⟩
    rw [pow_succ] at ha hb hc
    have := ih a b c (by rw [Nat.bit_val] at ha; omega) (by rw [Nat.bit_val] at hb; omega)
      (by rw [Nat.bit_val] at hc; omega)
    simp only [Nat.xor_bit, Nat.land_bit, Nat.lor_bit]
    simp only [Nat.bit_val]
    cases a₀ <;> cases b₀ <;> cases c₀ <;> simp <;> omega

/-- Every binary digit of the number `s z` has a formula of depth at most `d`. -/
def BitsDepth (d : ℕ) (s : Word N → ℕ) : Prop := ∀ i, HasDepth d fun z => (s z).testBit i

namespace BitsDepth

variable {d e : ℕ} {p q r : Word N → ℕ}

theorem mono (hp : BitsDepth d p) (hde : d ≤ e) : BitsDepth e p := fun i => (hp i).mono hde

theorem zero : BitsDepth (N := N) d fun _ => 0 := fun i =>
  (HasDepth.const false).congr fun _ => (Nat.zero_testBit i).symm

theorem toNat {g : Word N → Bool} (hg : HasDepth d g) : BitsDepth d fun z => (g z).toNat := by
  intro i
  cases i with
  | zero =>
    refine hg.congr fun z => ?_
    change g z = (g z).toNat.testBit 0
    cases g z <;> simp
  | succ i =>
    refine (HasDepth.const false).congr fun z => ?_
    change false = (g z).toNat.testBit (i + 1)
    rw [Nat.testBit_add_one]
    cases g z <;> simp

/-- Three words become two with the same sum, in constant depth. -/
theorem three_to_two (hp : BitsDepth d p) (hq : BitsDepth d q) (hr : BitsDepth d r) :
    ∃ s t : Word N → ℕ, BitsDepth (d + 4) s ∧ BitsDepth (d + 4) t ∧
      ∀ z, s z + t z = p z + q z + r z := by
  refine ⟨fun z => p z ^^^ q z ^^^ r z,
    fun z => 2 * ((p z &&& q z) ||| (r z &&& (p z ||| q z))), fun i => ?_, fun i => ?_,
    fun z => carry_save _ _ _⟩
  · refine (((hp i).xor (hq i)).xor ((hr i).mono (by omega))).congr fun z => ?_
    simp only [Nat.testBit_xor]
  · cases i with
    | zero => exact (HasDepth.const false).congr fun z => by simp [Nat.testBit_zero]
    | succ i =>
      refine ((((hp i).and (hq i)).mono (e := d + 2) (by omega)).or
        (((hr i).mono (e := d + 1) (by omega)).and ((hp i).or (hq i)))).mono (by omega) |>.congr
          fun z => ?_
      rw [Nat.testBit_add_one, Nat.mul_div_cancel_left _ two_pos]
      simp only [Nat.testBit_or, Nat.testBit_and]

/-- The carries of the ripple adder. -/
theorem hasDepth_carry (hp : BitsDepth d p) (hq : BitsDepth d q) (w : ℕ) : ∀ i,
    HasDepth (d + 3 * i) fun z =>
      BitVec.carry i (BitVec.ofNat w (p z)) (BitVec.ofNat w (q z)) false
  | 0 => (HasDepth.const false).congr fun z => by simp [BitVec.carry, Nat.mod_one]
  | i + 1 => by
    have h (s : Word N → ℕ) (hs : BitsDepth d s) :
        HasDepth (d + 3 * i) fun z => (BitVec.ofNat w (s z)).getLsbD i := by
      by_cases hi : i < w
      · exact ((hs i).mono (by omega)).congr fun z => by
          rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      · exact (HasDepth.const false).congr fun z => by
          rw [BitVec.getLsbD_ofNat, decide_eq_false hi, Bool.false_and]
    refine ((h p hp).atLeastTwo (h q hq) (hasDepth_carry hp hq w i)).congr fun z => ?_
    rw [BitVec.carry_succ]

/-- "Ripple addition." The digit in place `i` of a sum has depth `O(i)`. -/
theorem hasDepth_add (hp : BitsDepth d p) (hq : BitsDepth d q) (i : ℕ) :
    HasDepth (d + 3 * i + 4) fun z => (p z + q z).testBit i := by
  refine (((hp i).mono (e := d + 3 * i + 2) (by omega)).xor
    (((hq i).mono (by omega)).xor (hasDepth_carry hp hq (i + 1) i))).congr fun z => ?_
  have h := BitVec.getLsbD_add (Nat.lt_succ_self i) (BitVec.ofNat (i + 1) (p z))
    (BitVec.ofNat (i + 1) (q z))
  rw [← BitVec.ofNat_add] at h
  simp only [BitVec.getLsbD_ofNat, Nat.lt_succ_self, decide_true, Bool.true_and] at h
  exact h.symm

end BitsDepth

theorem mod_two_pow_succ (x i : ℕ) :
    x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x.testBit i).toNat := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit]

/-- "Comparison with a threshold", one digit at a time. -/
theorem hasDepth_compare {d : ℕ} {s : Word N → ℕ}
    (hs : ∀ i, HasDepth (d + 3 * i + 4) fun z => (s z).testBit i) (t : ℕ) : ∀ i,
    HasDepth (d + 3 * i + 2) fun z => decide (t % 2 ^ i ≤ s z % 2 ^ i)
  | 0 => (HasDepth.const true).congr fun z => by simp [Nat.mod_one]
  | i + 1 => by
    have ih := (hasDepth_compare hs t i).mono (e := d + 3 * i + 4) (by omega)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have ht := Nat.mod_lt t hpos
    cases hti : t.testBit i
    · refine ((hs i).or ih).mono (by omega) |>.congr fun z => ?_
      have hz := Nat.mod_lt (s z) hpos
      simp only [mod_two_pow_succ, hti]
      cases (s z).testBit i
      all_goals simp
      omega
    · refine ((hs i).and ih).mono (by omega) |>.congr fun z => ?_
      have hz := Nat.mod_lt (s z) hpos
      simp only [mod_two_pow_succ, hti]
      cases (s z).testBit i
      all_goals simp
      omega

/-- The sum of at most `2^k` bits is the sum of two words whose digits have depth `O(k)`. -/
theorem exists_two_words {ι : Type*} {d : ℕ} (ℓ : ι → Word N → Bool)
    (hℓ : ∀ j, HasDepth d (ℓ j)) : (k : ℕ) → (s : Finset ι) → s.card ≤ 2 ^ k →
      ∃ p q : Word N → ℕ, BitsDepth (d + 8 * k) p ∧ BitsDepth (d + 8 * k) q ∧
        ∀ z, p z + q z = ∑ j ∈ s, (ℓ j z).toNat
  | 0, s, hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨_, _, .zero, .zero, fun _ => rfl⟩
    · have : s = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun i hi => Finset.card_le_one.mp hs i hi j hj⟩
      subst this
      exact ⟨_, _, .toNat (hℓ j), .zero, fun z => by simp⟩
  | k + 1, s, hs => by
    classical
    obtain ⟨t, u, hd, rfl, ht, hu⟩ := exists_halves hs
    obtain ⟨p, q, hp, hq, h₁⟩ := exists_two_words ℓ hℓ k t ht
    obtain ⟨p', q', hp', hq', h₂⟩ := exists_two_words ℓ hℓ k u hu
    obtain ⟨a, b, ha, hb, h₃⟩ := hp.three_to_two hq hp'
    obtain ⟨a', b', ha', hb', h₄⟩ := ha.three_to_two hb (hq'.mono (Nat.le_add_right _ 4))
    refine ⟨a', b', ha'.mono (by omega), hb'.mono (by omega), fun z => ?_⟩
    rw [h₄, h₃, Finset.sum_union hd, ← h₁, ← h₂]
    omega

/-- Whether at least `t` of at most `2^k` bits are ones, in depth `O(k)`. -/
theorem hasDepth_le_sum {ι : Type*} {d : ℕ} (ℓ : ι → Word N → Bool)
    (hℓ : ∀ j, HasDepth d (ℓ j)) {k : ℕ} {s : Finset ι} (hs : s.card ≤ 2 ^ k) (t : ℕ) :
    HasDepth (d + 11 * k + 5) fun z => decide (t ≤ ∑ j ∈ s, (ℓ j z).toNat) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_two_words ℓ hℓ k s hs
  have hsum (z : Word N) : p z + q z < 2 ^ (k + 1) := by
    rw [h z, pow_succ]
    have : ∑ j ∈ s, (ℓ j z).toNat ≤ s.card := by
      refine (Finset.sum_le_sum fun j _ => Bool.toNat_le (ℓ j z)).trans ?_
      simp
    have := Nat.two_pow_pos k
    omega
  by_cases ht : t < 2 ^ (k + 1)
  · refine (hasDepth_compare (hp.hasDepth_add hq) t (k + 1)).mono (by omega) |>.congr fun z => ?_
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hsum z), h z]
  · refine (HasDepth.const false).congr fun z => ?_
    have := hsum z
    rw [h z] at this
    exact (decide_eq_false (by omega)).symm

/-! ### Parity and thresholds -/

theorem hasDepth_parity : HasDepth (2 * Nat.clog 2 N) (parity (N := N)) := by
  have h := hasDepth_fold_xor (N := N) (d := 0) (fun j z => z j)
    (fun j => (HasDepth.lit j false).congr fun z => Bool.xor_false _) (Nat.clog 2 N) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.le_pow_clog one_lt_two N)
  exact h.mono (by omega)

theorem hasDepth_threshold (t : ℕ) :
    HasDepth (11 * Nat.clog 2 N + 5) (threshold (N := N) t) := by
  have h := hasDepth_le_sum (N := N) (d := 0) (k := Nat.clog 2 N) (s := Finset.univ)
    (fun j z => z j) (fun j => (HasDepth.lit j false).congr fun z => Bool.xor_false _)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.le_pow_clog one_lt_two N) t
  exact h.mono (by omega)

end TrulyConcurrentDebate
