module

public import TrulyConcurrentDebate.Sketch

/-!
# Examples of the disagreement sketch

Example 4.2 decodes a disputed bit. Example C.1 gives a concrete seed length, and needs two binomial
tails, which are summed exactly.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Example 4.2 -/

namespace DisputedBit

variable {N : ℕ} (hN : 6 ≤ N)

/-- The ones `{1, 3, 6}` retained in the first word. -/
def first : Finset (Fin N) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩}

/-- The ones `{1, 6}` retained in the second word. -/
def second : Finset (Fin N) := {⟨0, by omega⟩, ⟨5, by omega⟩}

/-- Address three. -/
def address : Fin N := ⟨2, by omega⟩

theorem symmDiff_eq : symmDiff (first hN) (second hN) = {address hN} := by
  ext j
  simp only [Finset.mem_symmDiff, first, second, address, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

/-- **Example 4.2**. "The two XORs give `ι(3)`, the sums differ by `u^3`, and the counts are three
and two. Thus we should inspect address three, with predictions one and zero respectively." -/
theorem decoding {F K : Type} [Field F] [Field K] [CharP F 2] [CharP K 2] {ℓ : ℕ}
    (e : F ≃+ (Fin ℓ → ZMod 2)) (hℓ : N < 2 ^ ℓ) (u : K) :
    (triple e u (first hN)).1.val = 3 ∧ (triple e u (second hN)).1.val = 2 ∧
      (triple e u (first hN)).2.1 + (triple e u (second hN)).2.1 = label e (address hN) ∧
      (triple e u (first hN)).2.2 + (triple e u (second hN)).2.2 = u ^ 3 ∧
      readPair e u (triple e u (first hN)) (triple e u (second hN)) =
        some (address hN, true, false) := by
  have hread := readPair_isolated e hℓ u (symmDiff_eq hN)
  have h₁ : address hN ∈ first hN := by simp [address, first]
  have h₂ : address hN ∉ second hN := by simp [address, second]
  rw [decide_eq_true h₁, decide_eq_false h₂] at hread
  obtain ⟨hlabel, hprint⟩ := readPair_eq_some e hℓ hread
  refine ⟨?_, ?_, hlabel.symm, hprint, hread⟩
  · change (first hN).card = 3
    rw [first, Finset.card_eq_three]
    exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  · change (second hN).card = 2
    rw [second, Finset.card_eq_two]
    exact ⟨_, _, by simp, rfl⟩

end DisputedBit

/-! ### Summing binomial probabilities -/

/-- The term `C(r,i) a^i c^{r−i}`, computed from the previous one. -/
def binomialTerm (r a c : ℕ) : ℕ → ℕ
  | 0 => c ^ r
  | i + 1 => binomialTerm r a c i * (r - i) * a / ((i + 1) * c)

/-- The sum of the first `k` terms. -/
def binomialSum (r a c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => binomialSum r a c k + binomialTerm r a c k

theorem binomialTerm_eq {r a c : ℕ} (hc : 0 < c) : (i : ℕ) → i ≤ r →
    binomialTerm r a c i = r.choose i * a ^ i * c ^ (r - i)
  | 0, _ => by simp [binomialTerm]
  | i + 1, hi => by
    rw [binomialTerm, binomialTerm_eq hc i (by omega)]
    refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
    have h₁ : c ^ (r - i) = c ^ (r - (i + 1)) * c := by
      rw [← pow_succ]
      congr 1
      omega
    calc r.choose i * a ^ i * c ^ (r - i) * (r - i) * a
        = r.choose i * (r - i) * (a ^ (i + 1) * c ^ (r - i)) := by ring
      _ = r.choose (i + 1) * (i + 1) * (a ^ (i + 1) * c ^ (r - i)) := by
          rw [Nat.choose_succ_right_eq]
      _ = _ := by rw [h₁]; ring

theorem binomialSum_eq {r a c : ℕ} (hc : 0 < c) : (k : ℕ) → k ≤ r + 1 →
    binomialSum r a c k = ∑ i ∈ Finset.range k, r.choose i * a ^ i * c ^ (r - i)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [binomialSum, binomialSum_eq hc k (by omega), Finset.sum_range_succ,
      binomialTerm_eq hc k (by omega)]

/-- An exact lower tail at success probability `a/(a+c)`. Here `8k` is the number of trials, so the
event is `Bin(8k, a/(a+c)) < k`. -/
theorem lowerTail_eq_sum {k a c : ℕ} (hc : 0 < c) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hp : p = a / (a + c : ℕ)) :
    lowerTail (8 * k) p h₀ h₁ = binomialSum (8 * k) a c k / ((a + c) ^ (8 * k) : ℕ) := by
  rw [lowerTail, Pr_weight_hiddenSet h₀ h₁ fun i => 8 * i < 8 * k,
    show 8 * k + 1 = k + (7 * k + 1) by omega, Finset.sum_range_add]
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun i _ => by
    rw [ite_eq_right (by omega), mul_zero, mul_zero])) (add_zero _)
  have hac : (0 : ℝ) < (a + c : ℕ) := Nat.cast_pos.mpr (by omega)
  have hq : 1 - p = c / (a + c : ℕ) := by
    rw [hp, eq_div_iff hac.ne', sub_mul, div_mul_cancel₀ _ hac.ne']
    push_cast
    ring
  rw [binomialSum_eq hc k (by omega), Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [ite_eq_left (by omega), mul_one, hq, hp, div_pow, div_pow, div_mul_div_comm, ← pow_add,
    show i + (8 * k - i) = 8 * k by omega]
  push_cast
  ring

/-! ### Example C.1 -/

namespace SeedLength

/-- "`Pr[Bin(224, 3/16) < 28]`" is below `1/160`. -/
theorem ineligible : lowerTail 224 (3 / 16) (by norm_num) (by norm_num) < 1 / 160 := by
  rw [lowerTail_eq_sum (k := 28) (a := 3) (c := 13) (by norm_num) _ _ (by norm_num),
    div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show binomialSum (8 * 28) 3 13 28 * 160 < (3 + 13) ^ (8 * 28) by decide +kernel)

/-- "`Pr[Bin(224, 1/16) ≥ 28]`" is below `1/160`. -/
theorem overshoot : upperTail 224 (1 / 16) (by norm_num) (by norm_num) < 1 / 160 := by
  have h := lowerTail_eq (r := 224) (p := 1 / 16) (by norm_num) (by norm_num)
  have h₁ : 159 / 160 < lowerTail 224 (1 / 16) (by norm_num) (by norm_num) := by
    rw [lowerTail_eq_sum (k := 28) (a := 1) (c := 15) (by norm_num) _ _ (by norm_num),
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (show 159 * (1 + 15) ^ (8 * 28) < binomialSum (8 * 28) 1 15 28 * 160 by
      decide +kernel)
  linarith

/-- "`3(241/256)^104`" is below `1/160`. -/
theorem no_isolation : 3 * (241 / 256 : ℝ) ^ 104 < 1 / 160 := by norm_num

/-- "`104·10^6/2^34`" is below `1/160`. -/
theorem false_pass : (104 : ℝ) * 10 ^ 6 / 2 ^ 34 < 1 / 160 := by norm_num

/-- The number of levels for `N = 10^6` is `ℓ = ⌈log(2N)⌉ = 21`. -/
theorem levels : Nat.clog 2 (2 * 10 ^ 6) = 21 :=
  le_antisymm (Nat.clog_le_of_le_pow (by norm_num)) <| by
    by_contra! h
    have h₁ := Nat.le_pow_clog one_lt_two (2 * 10 ^ 6)
    have h₂ : 2 ^ Nat.clog 2 (2 * 10 ^ 6) ≤ 2 ^ 20 := Nat.pow_le_pow_right two_pos (by omega)
    norm_num at h₂ h₁
    omega

/-- **Example C.1** (a concrete seed length). "Set `ε = 1/10`, `η = ε/4 = 1/40` and `N = 10^6`.
Sharper binomial tails allow `R = 224`, `R' = 104`, `ℓ = 21`, `b = 34`." "Thus `m = 9442` bits
suffice." The coarse strings have `224·21 = 4704` bits and the fine blocks `104·(20+21+34) = 7800`
bits. -/
theorem seed_length : ∃ S : Sketch (10 ^ 6) 21 (Word 9442) (Word 4704) (Word 7800),
    ∀ x x' : Word (10 ^ 6), x ≠ x' →
      1 - 1 / 40 ≤ Pr (uniform (Word 9442)) {v | S.Recovers v x x'} := by
  obtain ⟨S, hS⟩ := exists_sketch (N := 10 ^ 6) (ℓ := 21) (R := 224) (R' := 104) (b := 34) (k := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, fun x x' hx => le_trans ?_ (hS x x' hx)⟩
  have h₁ := ineligible
  have h₂ := overshoot
  have h₃ := no_isolation
  have h₄ := false_pass
  push_cast
  linarith

end SeedLength

end TrulyConcurrentDebate
