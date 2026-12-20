module

public import TrulyConcurrentDebate.PublicLowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Public rounds at a polylogarithmic budget

The bounded-error part of Theorem 1.2. With `O(log^C N)` bits, public debate needs
`Ω(log N / log log N)` rounds, and for `C > 1` exact protocols attain this order. The lower bound
follows the proofs of Lemma 3.3 and Corollary 3.5 uniformly in the number of rounds, so it depends
on the switching lemma.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open PublicDebate
open Real (log logb)

/-! ### Sizes that are uniform in the number of rounds -/

theorem clog_le_logb_add_one {K : ℕ} (hK : 1 ≤ K) : (Nat.clog 2 K : ℝ) ≤ logb 2 K + 1 := by
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (b := (2 : ℕ)) (by norm_num)
    (Nat.one_le_cast.mpr hK))
  rw [Real.natCeil_logb_natCast] at h
  exact h.le

/-- The list lengths of Appendix B and Lemma 3.3 for a precision of order `1/r`. -/
theorem listLength_le_of_rounds {n : ℕ} {η G X : ℝ} (hη : 0 < η) (h : 1 / η ^ 2 ≤ G * X ^ 2)
    (hX : 1 ≤ X) : (listLength n η : ℝ) ≤ (n + 1) * ((G + 1) * X ^ 2) := by
  have h₁ := listLength_le (b := n + 1) (by omega) hη
  rw [Nat.add_sub_cancel] at h₁
  push_cast at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith

/-- "Then `B′ = O(P^{C+1})`, `s = O(P^{C+3})` and `L = O(P)`." We keep a single quantity `X` that is
at least `r` and `B + 1 + log(n+1)`, and bound the bottom width `w` and the width `u` of the
switching lemma by powers of `X` that do not depend on `r`. -/
theorem exists_uniform_size_bounds (Q : ℕ) {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ cw cu : ℝ, 0 < cw ∧ 0 < cu ∧ ∀ (r n B : ℕ) (X : ℝ), 1 ≤ r → (r : ℝ) ≤ X →
      (B : ℝ) + 1 + log (n + 1) ≤ X → ∀ b s L w S u : ℕ,
        b = B + 1 + Nat.clog 2 (drawCount n (γ / (4 * r))) →
          s = listLength (b - 1) (γ / 8 / (2 * r)) → L = ⌈2 * ((r : ℝ) + 1) / (γ / 8)⌉₊ →
            w = max 1 Q * (s * L) → S = gridSize (2 ^ b) s L ^ r →
              u = switchWidth (2 * r + 1) S n (γ / 4) →
                (w : ℝ) ≤ cw * X ^ 4 ∧ (u : ℝ) ≤ cu * X ^ 5 := by
  have hlog : 0 < log 2 := Real.log_pos one_lt_two
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 256 / γ ^ 2 + 1 := ⟨_, rfl⟩
  have hG₁ : 1 ≤ G := by
    rw [hG]
    exact le_add_of_nonneg_left (by positivity)
  have hlogG : 0 ≤ log G := Real.log_nonneg hG₁
  obtain ⟨cb, hcb⟩ : ∃ c : ℝ, c = 2 + (3 + log G) / log 2 := ⟨_, rfl⟩
  have hcb₀ : 0 < cb := by rw [hcb]; positivity
  obtain ⟨cs, hcs⟩ : ∃ c : ℝ, c = cb * G := ⟨_, rfl⟩
  have hcs₀ : 0 < cs := by rw [hcs]; positivity
  obtain ⟨cL, hcL⟩ : ∃ c : ℝ, c = 32 / γ + 1 := ⟨_, rfl⟩
  have hcL₀ : 0 < cL := by rw [hcL]; positivity
  obtain ⟨cg, hcg⟩ : ∃ c : ℝ, c = 2 + cs * cb + cb + 2 * (cs * cL) := ⟨_, rfl⟩
  have hcg₀ : 0 < cg := by rw [hcg]; positivity
  have hR : (0 : ℝ) < (max 1 Q : ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 Q))
  refine ⟨(max 1 Q : ℕ) * (cs * cL), 48 / γ / log 2 + cg + 1 / log 2 + 1, by positivity,
    by positivity, ?_⟩
  intro r n B X hr hrX hBX b s L w S u hb hs hL hw hS hu
  have hr₁ : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hX : 1 ≤ X := hr₁.trans hrX
  have hX₀ : 0 < X := by linarith
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB₀ : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hlogn : 0 ≤ log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpow {i j : ℕ} (hij : i ≤ j) : X ^ i ≤ X ^ j := pow_le_pow_right₀ hX hij
  have hprec (c : ℝ) (hc : 0 < c) (hc' : c ≤ 16) :
      1 / (γ / (c * r)) ^ 2 ≤ (G - 1) * X ^ 2 := by
    have h₂ : 1 / (γ / (c * r)) ^ 2 = c ^ 2 * r ^ 2 / γ ^ 2 := by field_simp
    rw [h₂, hG, add_sub_cancel_right, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul ?_ (pow_le_pow_left₀ hr₀.le hrX 2) (by positivity) (by norm_num)
    nlinarith
  -- the number `b` of bits that describe a menu
  have hbX : (b : ℝ) ≤ cb * X := by
    obtain ⟨K, hK⟩ : ∃ K, K = drawCount n (γ / (4 * r)) := ⟨_, rfl⟩
    have hK₁ : 1 ≤ K := hK ▸ listLength_pos n (by positivity)
    have hKX : (K : ℝ) ≤ (n + 1) * (G * X ^ 2) := by
      have := listLength_le_of_rounds (n := n) (η := γ / (4 * r)) (by positivity)
        (hprec 4 (by norm_num) (by norm_num)) hX
      rw [sub_add_cancel] at this
      exact hK ▸ this
    have hlogK : log K ≤ log (n + 1) + (log G + 2 * X) := by
      refine (Real.log_le_log (Nat.cast_pos.mpr hK₁) hKX).trans ?_
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have := Real.log_le_self hX₀.le
      push_cast
      linarith
    have hclog : (Nat.clog 2 K : ℝ) ≤ log K / log 2 + 1 := clog_le_logb_add_one hK₁
    have hdiv : log K / log 2 ≤ (3 + log G) / log 2 * X := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (hlogK.trans ?_) hlog.le
      nlinarith
    rw [hb, ← hK, hcb]
    push_cast
    nlinarith
  have hb₁ : 1 ≤ b := by omega
  have hb₀ : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  -- the length `s` of the lists
  have hs₀ : 0 < s := hs ▸ listLength_pos _ (by positivity)
  have hsX : (s : ℝ) ≤ cs * X ^ 3 := by
    have h₂ := listLength_le hb₁ (η := γ / 8 / (2 * r)) (by positivity)
    have h₃ : γ / 8 / (2 * r) = γ / (16 * r) := by field_simp; norm_num
    have h₄ : 1 / (γ / 8 / (2 * r)) ^ 2 + 1 ≤ G * X ^ 2 := by
      have := hprec 16 (by norm_num) le_rfl
      rw [h₃]
      nlinarith [hpow (show 0 ≤ 2 by omega)]
    rw [← hs] at h₂
    refine h₂.trans ((mul_le_mul hbX h₄ (by positivity) (by positivity)).trans_eq ?_)
    rw [hcs]
    ring
  -- the grid size `L`
  have hL₀ : 0 < L := hL ▸ Nat.ceil_pos.mpr (by positivity)
  have hL₁ : (0 : ℝ) < L := Nat.cast_pos.mpr hL₀
  have hLX : (L : ℝ) ≤ cL * X := by
    have h₂ := (Nat.ceil_lt_add_one (show 0 ≤ 2 * ((r : ℝ) + 1) / (γ / 8) by positivity)).le
    rw [← hL] at h₂
    have h₃ : 2 * ((r : ℝ) + 1) / (γ / 8) ≤ 32 / γ * X := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h₀.le
    rw [hcL]
    nlinarith
  have hsL : (s : ℝ) * L ≤ cs * cL * X ^ 4 :=
    (mul_le_mul hsX hLX hL₁.le (by positivity)).trans_eq (by ring)
  constructor
  · rw [hw, mul_assoc (_ : ℝ)]
    push_cast
    push_cast at hR
    exact mul_le_mul_of_nonneg_left hsL hR.le
  -- the size `S` of the formula
  have hg₄ := four_le_gridSize (Nat.one_le_two_pow (n := b)) hs₀ hL₀
  have hgrid : logb 2 (gridSize (2 ^ b) s L) ≤ cg * X ^ 4 := by
    refine (logb_gridSize_le (b := b) hs₀ hL₀).trans ?_
    have h₂ : (s : ℝ) * b ≤ cs * cb * X ^ 4 :=
      (mul_le_mul hsX hbX hb₀ (by positivity)).trans_eq (by ring)
    have h₃ : cb * X ≤ cb * X ^ 4 :=
      mul_le_mul_of_nonneg_left ((pow_one X).symm.trans_le (hpow (by omega))) hcb₀.le
    have h₄ : 1 ≤ X ^ 4 := one_le_pow₀ hX
    rw [hcg]
    linarith
  have hS₁ : 1 ≤ S := hS ▸ Nat.one_le_pow _ _ (by omega)
  have hlogS : logb 2 S ≤ cg * X ^ 5 := by
    rw [hS, Nat.cast_pow, Real.logb_pow]
    refine (mul_le_mul hrX hgrid (Real.logb_nonneg one_lt_two ?_) hX₀.le).trans_eq (by ring)
    exact Nat.one_le_cast.mpr (by omega)
  have huS := switchWidth_le (n := n) (d := 2 * r + 1) (by omega) hS₁
    (show 0 < γ / 4 by positivity) (by linarith)
  rw [← hu] at huS
  have hfirst : logb 2 (4 * (2 * r + 1 : ℕ) / (γ / 4)) ≤ 48 / γ / log 2 * X := by
    rw [Real.logb, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((Real.log_le_self (by positivity)).trans ?_) hlog.le
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h₀.le
    push_cast
    linarith
  have hlast : log ((n : ℝ) + 1) / log 2 ≤ 1 / log 2 * X := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) hlog.le
  have h₅ : X ≤ X ^ 5 := (pow_one X).symm.trans_le (hpow (by omega))
  have h₆ : 48 / γ / log 2 * X ≤ 48 / γ / log 2 * X ^ 5 :=
    mul_le_mul_of_nonneg_left h₅ (by positivity)
  have h₇ : 1 / log 2 * X ≤ 1 / log 2 * X ^ 5 := mul_le_mul_of_nonneg_left h₅ (by positivity)
  have h₈ : 1 ≤ X ^ 5 := one_le_pow₀ hX
  linarith

/-! ### The lower bound -/

/-- "The rounded value is the mean of its grid tests and has gap at least `λ = γ/4`, so one test has
at least this gap." -/
theorem exists_test {n L : ℕ} (hL : 0 < L) {U : Word n → ℕ} (hU : ∀ z, U z ≤ L) :
    ∃ k, 1 ≤ k ∧ k ≤ L ∧
      layerGap (fun z => (U z : ℝ) / L) ≤ layerGap (indicator fun z => k ≤ U z) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hmean : (fun z => (U z : ℝ) / L) =
      fun z => expect (uniform (Fin L)) fun k => indicator (fun z => k.val + 1 ≤ U z) z := by
    funext z
    rw [expect_uniform, Fintype.card_fin]
    congr 1
    have hcount : ∑ k : Fin L, (if k.val < U z then (1 : ℝ) else 0) = U z := by
      rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (hU z)]
    rw [← hcount]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold indicator
    by_cases hk : k.val < U z
    · rw [ite_eq_left hk, ite_eq_left (show k.val + 1 ≤ U z from hk)]
    · rw [ite_eq_right hk, ite_eq_right (show ¬ k.val + 1 ≤ U z from hk)]
  obtain ⟨k, hk⟩ := exists_le_expect (uniform (Fin L)) fun k =>
    layerGap (indicator fun z => k.val + 1 ≤ U z)
  refine ⟨k + 1, by omega, k.isLt, le_trans ?_ hk⟩
  rw [layerGap, hmean, layerMean_expect, layerMean_expect, ← expect_sub]
  exact abs_expect_le _ _

/-- "`log n = O_{γ,C}(r log log n)`." The bound `n ≤ max{256, 4/λ} w (64u)^{2r−1}`, with `w` and `u`
polynomial in `X` uniformly in `r`, gives `log n = O(r (1 + log X))`. The game may be any public
debate of cost `B` with at most `r ≤ X` rounds, where `B + 1 + log(n+1) ≤ X`. -/
theorem SwitchingLemma.log_le (hs : SwitchingLemma 16) (Q : ℕ) {γ : ℝ} (h₀ : 0 < γ) (h₁ : γ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r n : ℕ) (D : PublicDebate r) (J : ReadingJudge D.Path n Q) (E : D.PaidBits)
      (X : ℝ), 1 ≤ r → (r : ℝ) ≤ X → (E.cost : ℝ) + 1 + log (n + 1) ≤ X →
        γ ≤ layerGap (D.readingProtocol J).value → log n ≤ K * r * (1 + log X) := by
  obtain ⟨cw, cu, hcw, hcu, hsize⟩ := exists_uniform_size_bounds Q h₀ h₁
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 1 (max (max 256 (4 / (γ / 4)) * cw) (64 * cu)) := ⟨_, rfl⟩
  have hA₁ : 1 ≤ A := hA ▸ le_max_left _ _
  have hAw : max 256 (4 / (γ / 4)) * cw ≤ A := hA ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hAu : 64 * cu ≤ A := hA ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hlogA : 0 ≤ log A := Real.log_nonneg hA₁
  refine ⟨2 * (log A + 5), by linarith, fun r n D J E X hr hrX hEX hgap => ?_⟩
  have hr₁ : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hX : 1 ≤ X := hr₁.trans hrX
  have hlogX : 0 ≤ log X := Real.log_nonneg hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.log_zero]
    positivity
  obtain ⟨G, hM, hgap', -⟩ := exists_basicGame hr D J E h₀ hgap
  obtain ⟨b, hb⟩ : ∃ b, b = E.cost + 1 + Nat.clog 2 (drawCount n (γ / (4 * r))) := ⟨_, rfl⟩
  have hb₁ : 1 ≤ b := by omega
  have hM' : G.debate.MenusLE (2 ^ (b - 1 + 1)) := hM.mono (by
    rw [Nat.sub_add_cancel hb₁, hb, pow_add 2 (E.cost + 1)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two _))
  have hκ : 0 < γ / 8 := by positivity
  obtain ⟨s, hsdef⟩ : ∃ s, s = listLength (b - 1) (γ / 8 / (2 * r)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈2 * ((r : ℝ) + 1) / (γ / 8)⌉₊ := ⟨_, rfl⟩
  have hs₀ : 0 < s := hsdef ▸ listLength_pos _ (by positivity)
  have hL₀ : 0 < L := hL ▸ Nat.ceil_pos.mpr (by positivity)
  obtain ⟨U, hU, hform⟩ := exists_grid hr hκ G hM' (φ := bit)
    (fun t => by cases t <;> simp) hsdef hL
  have hgapU : γ / 4 ≤ layerGap fun z => (U z : ℝ) / L := by
    have := layerGap_le_add (δ := γ / 8) (G := G.value fun z t => bit (t.eval z))
      (G' := fun z => (U z : ℝ) / L) fun z => by
        rw [abs_le]
        constructor <;> linarith [(hU z).2.1, (hU z).2.2]
    linarith
  obtain ⟨k, hk₁, hkL, hk⟩ := exists_test hL₀ fun z => (hU z).1
  have hf := hform k hk₁ hkL
  rw [Nat.sub_add_cancel hb₁] at hf
  obtain ⟨w, hw⟩ : ∃ w, w = max 1 Q * (s * L) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = gridSize (2 ^ b) s L ^ r := ⟨_, rfl⟩
  have hw₁ : 1 ≤ w := hw ▸ Nat.mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 Q)) (by positivity)
  have hS₁ : 1 ≤ S := hS ▸ Nat.one_le_pow _ _ (by
    have := four_le_gridSize (Nat.one_le_two_pow (n := b)) hs₀ hL₀
    omega)
  have hdim := distinguishing_middle_layers hs (w := w) (S := S) (by omega) hw₁ hS₁
    (hf.mono (hw ▸ Nat.mul_le_mul_right _ (le_max_right 1 Q)) hS.ge) (show 0 < γ / 4 by positivity)
    (by linarith) (hgapU.trans hk)
  obtain ⟨hwX, huX⟩ := hsize r n E.cost X hr hrX hEX b s L w S _ hb hsdef hL hw hS rfl
  generalize switchWidth (2 * r + 1) S n (γ / 4) = u at hdim huX
  have hbase : (n : ℝ) ≤ (A * X ^ 5) ^ (2 * r) := by
    have h₂ : max 256 (4 / (γ / 4)) * (w : ℝ) ≤ A * X ^ 5 := by
      calc max 256 (4 / (γ / 4)) * (w : ℝ) ≤ max 256 (4 / (γ / 4)) * (cw * X ^ 4) :=
            mul_le_mul_of_nonneg_left hwX (by positivity)
        _ = max 256 (4 / (γ / 4)) * cw * X ^ 4 := by ring
        _ ≤ A * X ^ 5 := mul_le_mul hAw (pow_le_pow_right₀ hX (by omega)) (by positivity)
            (by linarith)
    have h₃ : 64 * (u : ℝ) ≤ A * X ^ 5 := by
      calc 64 * (u : ℝ) ≤ 64 * (cu * X ^ 5) := by linarith
        _ = 64 * cu * X ^ 5 := by ring
        _ ≤ A * X ^ 5 := mul_le_mul_of_nonneg_right hAu (by positivity)
    calc (n : ℝ) ≤ _ := hdim
      _ ≤ A * X ^ 5 * (A * X ^ 5) ^ (2 * r + 1 - 2) :=
          mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)
      _ = (A * X ^ 5) ^ (2 * r) := by
          rw [← pow_succ']
          congr 1
          omega
  have hlogn := Real.log_le_log (Nat.cast_pos.mpr hn) hbase
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlogn
  push_cast at hlogn
  refine hlogn.trans ?_
  have h₄ : log A + 5 * log X ≤ (log A + 5) * (1 + log X) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₄ (show (0 : ℝ) ≤ 2 * r by positivity)]

/-- The bound on `log n` for a debate about a decision that is separated by an encoding of `n`
bits. -/
theorem SwitchingLemma.log_le_of_separates (hs : SwitchingLemma 16) (Q : ℕ) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r n N : ℕ) (σ : Substitution n N) (f : Problem N)
      (c : Bool) (D : PublicDebate r) (J : ReadingJudge D.Path N Q) (E : D.PaidBits) (X : ℝ),
        1 ≤ n → Separates σ f c → (D.readingProtocol J).Directional f ε → 1 ≤ r → (r : ℝ) ≤ X →
          (E.cost : ℝ) + 1 + log (n + 1) ≤ X → log n ≤ K * r * (1 + log X) := by
  obtain ⟨K, hK, hlog⟩ := hs.log_le Q (γ := 1 - 2 * ε) (by linarith) (by linarith)
  refine ⟨K, hK, fun r n N σ f c D J E X hn hσ hf hr hrX hX => ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hgap := hσ.le_layerGap hf
  refine hlog r n D (fun h => (J h).map (ReadTree.pullback σ)) E X hr hrX hX ?_
  rw [D.readingProtocol_pullback]
  exact hgap

/-- "Recover the round bound." Here `l = log N`, the budget is `A l^C`, and `a = log n` is at least
`l/4`. -/
theorem le_rounds_of_log_le {A C K L l B r a w : ℝ} (hA : 0 < A) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hl : 2 ≤ l) (hL : 4 * L ≤ l) (hr : 1 ≤ r) (hB : B ≤ A * l ^ C) (hw : w ≤ log 2 + l * log 2)
    (ha : l * log 2 ≤ L + a) (h : ∀ X, r ≤ X → B + 1 + w ≤ X → a ≤ K * r * (1 + log X)) :
    1 / (4 * (K * (1 + log (A + 3) + C))) * (l / logb 2 l) ≤ r := by
  have hlogA : 0 ≤ log (A + 3) := Real.log_nonneg (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + log (A + 3) + C := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := by linarith
  have hKM : 1 ≤ K * M := one_le_mul_of_one_le_of_one_le hK hM₁
  have hlog₂ : 0 < log 2 := Real.log_pos one_lt_two
  have hlog₁ : log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog₃ : 1 / 2 < log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨y, hy⟩ : ∃ y, y = logb 2 l := ⟨_, rfl⟩
  have hy₁ : 1 ≤ y := by
    rw [hy, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos hl
  rw [← hM, ← hy]
  have hlC : l ≤ l ^ C := Real.self_le_rpow_of_one_le (by linarith) hC
  have hlC₀ : 0 < l ^ C := by linarith
  have hKMy : 1 ≤ 4 * (K * M) * y := one_le_mul_of_one_le_of_one_le (by linarith) hy₁
  rw [div_mul_div_comm, one_mul, div_le_iff₀ (by linarith)]
  rcases le_or_gt r ((A + 3) * l ^ C) with hrX | hrX
  · have hbudget : B + 1 + w ≤ (A + 3) * l ^ C := by
      have : l * log 2 ≤ l := mul_le_of_le_one_right (by linarith) hlog₁.le
      linarith
    have hmain := h _ hrX hbudget
    have hlogl : log l ≤ y := by
      have h₂ : log l = y * log 2 := by rw [hy, Real.logb, div_mul_cancel₀ _ hlog₂.ne']
      rw [h₂]
      exact mul_le_of_le_one_right (by linarith) hlog₁.le
    have hlogX : 1 + log ((A + 3) * l ^ C) ≤ M * y := by
      rw [Real.log_mul (by linarith) hlC₀.ne', Real.log_rpow (by linarith), hM]
      have h₂ : C * log l ≤ C * y := mul_le_mul_of_nonneg_left hlogl (by linarith)
      have h₃ : 1 + log (A + 3) ≤ (1 + log (A + 3)) * y :=
        le_mul_of_one_le_right (by linarith) hy₁
      linarith
    have h₂ : K * r * (1 + log ((A + 3) * l ^ C)) ≤ K * r * (M * y) :=
      mul_le_mul_of_nonneg_left hlogX (mul_nonneg (by linarith) (by linarith))
    have h₃ : l * (1 / 2) ≤ l * log 2 := mul_le_mul_of_nonneg_left hlog₃.le (by linarith)
    linarith
  · have h₂ : l ≤ (A + 3) * l ^ C := by
      have : 0 ≤ A * l ^ C := by positivity
      linarith
    exact (h₂.trans hrX.le).trans (le_mul_of_one_le_right (by linarith) hKMy)

/-- **Theorem 1.2**, the lower bound at bounded error, assuming the switching lemma. "With
`O(log^C N)` bits, fixed `C ≥ 1`, public debate requires `Ω(log N/log log N)` rounds." Here the
budget is `A log^C N` for any `A > 0`. The bound holds for each of the three tasks, and it allows
public lotteries and private terminal randomness. -/
theorem Task.le_rounds (hs : SwitchingLemma 16) {T : Task} (hT : T.Interior) {ε : ℝ} (h₀ : 0 ≤ ε)
    (hε : ε < 1 / 2) {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A) : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (r : ℕ) (D : PublicDebate r) (J : RandomJudge D.Path N) (E : D.PaidBits), 1 ≤ r →
        (E.cost : ℝ) ≤ A * logb 2 N ^ C → (D.protocol J).Directional (T.problem N) ε →
          c * (logb 2 N / logb 2 (logb 2 N)) ≤ r := by
  obtain ⟨K₀, hK₀, hsep⟩ := Task.exists_separates hT
  obtain ⟨K, hK, hlog⟩ := hs.log_le_of_separates 1 h₀ hε
  have hlogA : 0 ≤ log (A + 3) := Real.log_nonneg (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max 2 (4 * log K₀)))
  refine ⟨1 / (4 * (K * (1 + log (A + 3) + C))), by positivity, max N₀ 3,
    fun N hN r D J E hr hcost hf => ?_⟩
  have hN₃ : 3 ≤ N := (le_max_right _ _).trans hN
  have hN₃' : (3 : ℝ) ≤ N := by exact_mod_cast hN₃
  have hl₀ : max 2 (4 * log K₀) ≤ logb 2 N := hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨n, σ, c, hn₁, hnN, hNn, hσ⟩ := hsep N hN₃
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have hlogN : log N = logb 2 N * log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  refine le_rounds_of_log_le (w := log (n + 1)) (a := log n) hA hC hK
    ((le_max_left _ _).trans hl₀) ((le_max_right _ _).trans hl₀) (Nat.one_le_cast.mpr hr) hcost
    ?_ ?_ fun X hrX hX => hlog r n N σ _ c D J E X hn₁ hσ hf hr hrX hX
  · rw [← hlogN, ← Real.log_mul two_ne_zero (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    have : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
    linarith
  · rw [← hlogN, ← Real.log_mul hK₀.ne' hn₀.ne']
    exact Real.log_le_log (by linarith) hNn

/-! ### The upper bound -/

/-- **Lemma 8.3** for a function of depth `d`, with `k` levels in each round. -/
theorem HasDepth.exists_grouped_debate {N : ℕ} [NeZero N] {d : ℕ} {g : Word N → Bool}
    (hg : HasDepth d g) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (D : PublicDebate (d ⌈/⌉ k + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (.total g) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ 2 + (2 ^ k - 1) * (d ⌈/⌉ k) := by
  obtain ⟨φ, hφ, h⟩ := hg
  obtain rfl : φ.eval = g := funext h
  exact ⟨_, Formula.judge k _ φ, Formula.isBasic_debate _ _ _,
    Formula.correct_debate (hφ.trans ((ceilDiv_le_iff_le_mul hk).mp le_rfl)), _,
    Formula.cost_debate_le _ _ _⟩

/-- "In the circuits just constructed `d = O(log N)`." Any grouping of their levels gives an exact
public debate. -/
theorem Task.exists_grouped_debate {N : ℕ} [NeZero N] (T : Task) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (D : PublicDebate ((12 * Nat.clog 2 N + 5) ⌈/⌉ k + 1)) (J : Judge D.Path N), D.IsBasic ∧
      (D.protocol J.toRandom).Correct (T.problem N) 0 ∧
      ∃ E : D.PaidBits, E.cost ≤ 2 + (2 ^ k - 1) * ((12 * Nat.clog 2 N + 5) ⌈/⌉ k) := by
  cases T with
  | parity => exact (hasDepth_parity.mono (by omega)).exists_grouped_debate hk
  | threshold θ => exact ((hasDepth_threshold _).mono (by omega)).exists_grouped_debate hk
  | audit =>
    obtain ⟨D, J, hD, hJ, hE⟩ :=
      (hasDepth_overdraft (AuditEncoding.schedule (auditSize N) N)).exists_grouped_debate hk
    exact ⟨D, J, hD, fun z => hJ ⟨z.val, trivial⟩, hE⟩

/-- **Theorem 1.2**, the upper bound. "For `C > 1`, exact protocols attain `O_C(log N/log log N)`
rounds with `O_C(log^C N/log log N)` bits." The proof groups `k = max{1, ⌊(C−1) log log N⌋}` levels
of the circuits of Proposition 8.4. The debates are basic, with no public draws, and the judge is
deterministic. -/
theorem Task.exists_fast_exact_debate (T : Task) {C : ℝ} (hC : 1 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (r : ℕ) (D : PublicDebate r) (J : Judge D.Path N)
      (E : D.PaidBits), D.IsBasic ∧ (D.protocol J.toRandom).Correct (T.problem N) 0 ∧
        (r : ℝ) ≤ K * (logb 2 N / logb 2 (logb 2 N)) ∧
          (E.cost : ℝ) ≤ K * (logb 2 N ^ C / logb 2 (logb 2 N)) := by
  have hC₀ : 0 < C - 1 := by linarith
  have hlim := (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hlim.eventually_ge_atTop 2).and
      (((Real.tendsto_logb_atTop one_lt_two).comp hlim).eventually_ge_atTop (2 / (C - 1))))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 58 / (C - 1) + 2 := ⟨_, rfl⟩
  have hK₀ : 0 < K := by rw [hK]; positivity
  refine ⟨K + 2, by positivity, max N₀ 1, fun N hN => ?_⟩
  have : NeZero N := ⟨by have := (le_max_right N₀ 1).trans hN; omega⟩
  obtain ⟨h₂, h₃⟩ := hN₀ N ((le_max_left _ _).trans hN)
  simp only [Function.comp_apply] at h₂ h₃
  have hclog := clog_le_logb_add_one ((le_max_right N₀ 1).trans hN)
  generalize logb 2 (N : ℝ) = l at h₂ h₃ hclog ⊢
  have hl₀ : 0 < l := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = logb 2 l := ⟨_, rfl⟩
  rw [← hy] at h₃ ⊢
  have hy₁ : 1 ≤ y := by
    rw [hy, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos h₂
  have hy₀ : 0 < y := by linarith
  have h2y : (2 : ℝ) ^ y = l := by rw [hy, Real.rpow_logb two_pos (by norm_num) hl₀]
  have hyl : y ≤ l := by
    have := Real.add_one_le_exp (y * log 2)
    rw [mul_comm, ← Real.rpow_def_of_pos two_pos, h2y] at this
    have h₄ : 1 / 2 < log 2 := by linarith [Real.log_two_gt_d9]
    have h₅ := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hy₁
    norm_num at h₅
    linarith
  rw [div_le_iff₀ hC₀] at h₃
  obtain ⟨k, hk⟩ : ∃ k, k = max 1 ⌊(C - 1) * y⌋₊ := ⟨_, rfl⟩
  have hfloor := Nat.lt_floor_add_one ((C - 1) * y)
  have hfloor' := Nat.floor_le (show 0 ≤ (C - 1) * y by positivity)
  have hkfloor : k = ⌊(C - 1) * y⌋₊ := by
    rw [hk, max_eq_right]
    exact Nat.le_floor (by push_cast; linarith)
  have hk₁ : 1 ≤ k := hk ▸ le_max_left _ _
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk₁
  have hkle : (k : ℝ) ≤ (C - 1) * y := hkfloor ▸ hfloor'
  have hkge : (C - 1) * y / 2 ≤ k := by
    rw [← hkfloor] at hfloor
    linarith
  obtain ⟨D, J, hD, hJ, E, hE⟩ := T.exists_grouped_debate (N := N) hk₁
  obtain ⟨e, he⟩ : ∃ e, e = (12 * Nat.clog 2 N + 5) ⌈/⌉ k := ⟨_, rfl⟩
  have hly : 1 ≤ l / y := (one_le_div hy₀).mpr hyl
  have heK : (e : ℝ) + 1 ≤ K * (l / y) := by
    have h₄ : (e : ℝ) ≤ (12 * Nat.clog 2 N + 5) / k + 1 := by
      rw [he, Nat.ceilDiv_eq_add_pred_div]
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hk₀, add_mul, div_mul_cancel₀ _ hk₀.ne', one_mul, Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h₅ : (12 * (Nat.clog 2 N : ℝ) + 5) / k ≤ 58 / (C - 1) * (l / y) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hk₀ (by positivity)]
      nlinarith
    rw [hK]
    linarith
  have hE₁ : E.cost ≤ 2 + (2 ^ k - 1) * e := he ▸ hE
  refine ⟨_, D, J, E, hD, hJ, ?_, ?_⟩
  · rw [← he]
    push_cast
    nlinarith
  · have h2k : (2 : ℝ) ^ k ≤ l ^ (C - 1) := by
      rw [← Real.rpow_natCast, ← h2y, ← Real.rpow_mul two_pos.le, mul_comm y]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hkle
    have hlC : l ^ (C - 1) * l = l ^ C := by
      rw [← Real.rpow_add_one hl₀.ne', sub_add_cancel]
    have hlC₁ : 1 ≤ l ^ (C - 1) := Real.one_le_rpow (by linarith) hC₀.le
    have hE' : (E.cost : ℝ) ≤ 2 + 2 ^ k * e := by
      refine (Nat.cast_le.mpr (hE₁.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right e (Nat.sub_le _ _)) 2))).trans_eq ?_
      push_cast
      ring
    have h₆ : (2 : ℝ) ^ k * e ≤ l ^ (C - 1) * (K * (l / y)) :=
      mul_le_mul h2k (by linarith) (Nat.cast_nonneg e) (by positivity)
    have h₇ : l ^ (C - 1) * (K * (l / y)) = K * (l ^ C / y) := by
      rw [← hlC]
      ring
    have h₈ : 1 ≤ l ^ C / y := by
      rw [← hlC, mul_div_assoc]
      exact one_le_mul_of_one_le_of_one_le hlC₁ hly
    rw [h₇] at h₆
    linarith

end TrulyConcurrentDebate
