module

public import TrulyConcurrentDebate.TwoBatches
public import TrulyConcurrentDebate.TwoStageBound

/-!
# The upper bounds of Theorem 8.8

Step 4 of the proof of Theorem 8.8: "Choose the parameters and count the communication." The
estimates of the sketch, of the test and of the field widths are those of Theorems 6.4 and 7.2.

Logarithms in bounds are written as `Nat.clog 2 (N + 1)` and `Nat.clog 2 (S + 2)` until the final
statements, where they become real logarithms.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Real

/-! ### Field widths and trials -/

/-- A question and its answer cost at most the bits of both. -/
theorem fieldWidth_sigma_le (α β : Type*) [Finite α] [Finite β] :
    fieldWidth (Σ _ : α, β) ≤ fieldWidth α + fieldWidth β := by
  rw [fieldWidth, Nat.card_congr (Equiv.sigmaEquivProd α β)]
  exact fieldWidth_prod_le α β

@[simp] theorem fieldWidth_unit : fieldWidth Unit = 0 := by
  simp [fieldWidth]

/-- "Choose … `T ≥ 2/(αε)`", for `α = 1/(2q)`. Then `1/(αT) ≤ ε/2`. -/
theorem exists_batchTrials {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) :
    ∃ T : ℕ, 1 ≤ T ∧ 1 / (1 / (2 * q) * (T : ℝ)) ≤ ε / 2 := by
  obtain ⟨T, hT⟩ := exists_nat_ge (2 / (1 / (2 * q) * ε))
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα : (0 : ℝ) < 1 / (2 * q) := by positivity
  generalize (1 : ℝ) / (2 * q) = α at *
  have hpos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  refine ⟨T, Nat.cast_pos.mp hpos, ?_⟩
  rw [div_le_iff₀ (by positivity)] at hT
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ### One batch -/

namespace OneBatch

variable {N : ℕ} {g : Word N → Bool} (P : OneBatch N g) (T : ℕ)

/-- The number of bits of a question and its answer. -/
theorem fieldWidth_le (c : OneCopy T) : fieldWidth (Σ _ : P.Question T c, P.Reply T c) ≤
    1 + P.m + (P.c + P.ℓ * P.f) + Nat.clog 2 (P.test.last + 1) + P.test.tape + P.q := by
  refine (fieldWidth_sigma_le _ _).trans ?_
  rcases c with i | ⟨i, t, _ | _ | _⟩
  · change fieldWidth Unit + fieldWidth Bool ≤ _
    rw [fieldWidth_unit, fieldWidth_bool]
    omega
  · change fieldWidth (Word P.m) + fieldWidth (Word (P.c + P.ℓ * P.f)) ≤ _
    rw [fieldWidth_word, fieldWidth_word]
    omega
  · change fieldWidth (Fin (P.test.last + 1)) + fieldWidth Bool ≤ _
    rw [fieldWidth_fin, fieldWidth_bool]
    omega
  · change fieldWidth (Word P.test.tape) + fieldWidth (Word P.q) ≤ _
    rw [fieldWidth_word, fieldWidth_word]
    omega

variable [NeZero N] [NeZero T] [NeZero P.q]

/-- The guarantees of Theorem 8.8 for one batch with the parameters chosen in its proof. -/
theorem guarantees {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {A K S : ℕ}
    (herr : 1 / (1 / (2 * P.q) * (T : ℝ)) ≤ ε / 2) (hδ : P.δ = ε / 32)
    (hℓ : P.ℓ = Nat.clog 2 (2 * N)) (hm : P.m ≤ A * P.ℓ) (hc : P.c ≤ A * P.ℓ) (hf : P.f ≤ A * P.ℓ)
    (hrec : ∀ x x' : Word N, x ≠ x' →
      1 - ε / 4 ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (htape : P.test.tape ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))
    (hlast : Nat.clog 2 (P.test.last + 1) ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2))) :
    (∀ z i, (P.batches T).protocol.SecuresWith z i (g z) ε (PMF.pure (P.honest T z i))) ∧
    (P.batches T).fixedFields.cost ≤ Nat.card (OneCopy T) * (1 + P.q + 8 * A + 2 * K) *
      (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (S + 2)) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hδ₀ : 0 < P.δ := by rw [hδ]; linarith
  have hδ₁ : P.δ < 1 / 4 := by rw [hδ]; linarith
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  rw [hℓ] at hm hc hf
  have : ∀ c : OneCopy T, Nonempty (Σ _ : P.Question T c, P.Reply T c) :=
    fun _ => ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  set W := 1 + P.q + 8 * A + 2 * K with hW
  refine ⟨fun z i => ?_, ?_⟩
  · intro ν
    refine (P.securesWith_honest (T := T) (η := ε / 4) (by linarith) hδ₀.le hδ₁ hrec z i ν).trans ?_
    rw [hδ]
    linarith
  · refine (cost_fixedFields_le _ fun c => (P.fieldWidth_le T c).trans
      (?_ : _ ≤ W * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (S + 2)))).trans_eq
        (mul_assoc _ _ _).symm
    clear hrec herr
    generalize Nat.clog 2 (P.test.last + 1) = a at *
    generalize P.test.tape = τ at *
    rw [hℓ, hW]
    generalize P.q = q at *
    generalize P.m = m at *
    generalize P.c = c at *
    generalize P.f = f at *
    generalize Nat.clog 2 (2 * N) = ℓ at *
    generalize Nat.clog 2 (N + 1) = x at *
    generalize Nat.clog 2 (S + 2) = y at *
    have hx : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
    have hx₁ : 1 ≤ x ^ 2 := hN'.trans hx
    have h₁ : A * ℓ ≤ 2 * A * x ^ 2 := by
      calc A * ℓ ≤ A * (2 * x ^ 2) := Nat.mul_le_mul_left A (by omega)
        _ = 2 * A * x ^ 2 := by ring
    have h₂ : ℓ * f ≤ 4 * A * x ^ 2 := by
      calc ℓ * f ≤ (2 * x) * (A * (2 * x)) :=
            Nat.mul_le_mul hℓ' (hf.trans (Nat.mul_le_mul_left A hℓ'))
        _ = 4 * A * x ^ 2 := by ring
    have h₃ : K * (x + y) ≤ K * (x ^ 2 + y) := Nat.mul_le_mul_left K (by omega)
    have h₄ : 1 + q ≤ (1 + q) * (x ^ 2 + y) := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ 1 + q + 2 * A * x ^ 2 + (2 * A * x ^ 2 + 4 * A * x ^ 2) + K * (x ^ 2 + y) +
          K * (x ^ 2 + y) := by omega
      _ = 1 + q + 8 * A * x ^ 2 + 2 * K * (x ^ 2 + y) := by ring
      _ ≤ (1 + q) * (x ^ 2 + y) + 8 * A * (x ^ 2 + y) + 2 * K * (x ^ 2 + y) :=
          Nat.add_le_add_right (Nat.add_le_add h₄ (Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by ring

end OneBatch

/-- Theorem 8.8 for one batch with its parameters chosen. The number `T` of trials depends on `ε`
alone. -/
theorem exists_oneBatch (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ T q K : ℕ, ∃ (_ : NeZero T) (_ : NeZero q), ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      ∃ (P : OneBatch N C.eval) (hq : P.q = q),
        have : NeZero P.q := hq ▸ inferInstance
        (∀ z i, (P.batches T).protocol.SecuresWith z i (C.eval z) ε
          (PMF.pure (P.honest T z i))) ∧
        (P.batches T).fixedFields.cost ≤
          K * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨A, hA⟩ := exists_simple_sketch (η := ε / 4) (by linarith) (by linarith)
  have hδ₀ : 0 < ε / 32 := by linarith
  have hδ₁ : ε / 32 < 1 / 4 := by linarith
  obtain ⟨q, K, hq, htest⟩ := exists_tableTest hPCPP (2 * A + 15) hδ₀ hδ₁
  obtain ⟨T, hT, herr⟩ := exists_batchTrials h₀ hq
  have hT' : NeZero T := ⟨by omega⟩
  have hq' : NeZero q := ⟨by omega⟩
  refine ⟨T, q, Nat.card (OneCopy T) * (1 + q + 8 * A + 2 * K), hT', hq', fun {N} _ C => ?_⟩
  have hN : 1 ≤ N := NeZero.one_le
  obtain ⟨m, c, f, hm, hc, hf, S, hS, hrec⟩ := hA N hN
  obtain ⟨E⟩ := nonempty_rowCode (k := 1 + 0 + (c + Nat.clog 2 (2 * N) * f)) (by omega)
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  obtain ⟨Q, htape, hlast⟩ := htest (τ := m) E hS.allRawZero hN (Nat.zero_le _)
    (by nlinarith) (by nlinarith) (hm.trans (by nlinarith)) (by simp) C
  let P : OneBatch N C.eval := ⟨S, E, Q⟩
  have : NeZero P.q := hq'
  exact ⟨P, rfl, P.guarantees T h₀ h₁ herr rfl rfl hm hc hf hrec htape hlast⟩

/-- **Theorem 8.8**, the upper bound for one batch. "For fixed `0<ε<1/2`" the protocol with one
batch of private questions attains (2.2) for any problem decided by a circuit of size `S` on `N`
bits with `O_ε(log²(N+1) + log(S+2))` bits, "the first table … with zero shift" and `T` trials.
"The number of copies depends only on `ε`." For polynomial-size circuits this is `O(log² N)`. -/
theorem one_batch (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (n : ℕ) (K : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ P : Batches N 1, Nat.card P.Copy = n ∧ P.protocol.Correct f ε ∧
        (P.fixedFields.cost : ℝ) ≤ K * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2)) := by
  obtain ⟨T, q, K, hT, hq, h⟩ := exists_oneBatch hPCPP h₀ h₁
  refine ⟨Nat.card (OneCopy T), K * 4, fun {N} hN f C hC => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, rfl, hP, hcost⟩ := h C
  refine ⟨P.batches T, rfl, Protocol.correct_of_securesWith hC fun z i => ⟨_, hP z i⟩, ?_⟩
  refine (Nat.cast_le.mpr hcost).trans ?_
  have h₂ := clog_succ_le_logb hN
  have h₃ := clog_le_logb_add_two (S := C.size)
  have h₄ : (Nat.clog 2 (N + 1) : ℝ) ^ 2 ≤ 4 * logb 2 (N + 1) ^ 2 := by
    calc _ ≤ (2 * logb 2 ((N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2
      _ = _ := by ring
  have h₅ : (0 : ℝ) ≤ logb 2 (C.size + 2) := by
    have : (0 : ℝ) ≤ Nat.clog 2 (C.size + 2) := Nat.cast_nonneg _
    linarith
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-! ### Two batches -/

namespace TwoBatches

variable {N : ℕ} {g : Word N → Bool} (P : TwoBatches N g) (T : ℕ)

/-- The number of bits of a question and its answer. -/
theorem fieldWidth_le (c : TwoCopy T) : fieldWidth (Σ _ : P.Question T c, P.Reply T c) ≤
    1 + P.m + P.ℓ + P.c + P.f + Nat.clog 2 (P.test.last + 1) + P.test.tape + P.q := by
  refine (fieldWidth_sigma_le _ _).trans ?_
  rcases c with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, b⟩
  · change fieldWidth Unit + fieldWidth Bool ≤ _
    rw [fieldWidth_unit, fieldWidth_bool]
    omega
  · change fieldWidth (Word P.m) + fieldWidth (Word P.c) ≤ _
    rw [fieldWidth_word, fieldWidth_word]
    omega
  · change fieldWidth (Fin (P.test.last + 1)) + fieldWidth Bool ≤ _
    rw [fieldWidth_fin, fieldWidth_bool]
    omega
  · change fieldWidth (Word P.test.tape) + fieldWidth (Word P.q) ≤ _
    rw [fieldWidth_word, fieldWidth_word]
    omega
  · change fieldWidth (Word P.m × Word P.ℓ) + fieldWidth (Word P.f) ≤ _
    have := fieldWidth_prod_le (Word P.m) (Word P.ℓ)
    rw [fieldWidth_word, fieldWidth_word] at this
    rw [fieldWidth_word]
    omega

variable [NeZero N] [NeZero T] [NeZero P.q]

/-- The guarantees of Theorem 8.8 for two batches with the parameters chosen in its proof. -/
theorem guarantees {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {A K S : ℕ}
    (herr : 1 / (1 / (2 * P.q) * (T : ℝ)) ≤ ε / 2) (hδ : P.δ = ε / 32)
    (hℓ : P.ℓ = Nat.clog 2 (2 * N)) (hm : P.m ≤ A * P.ℓ) (hc : P.c ≤ A * P.ℓ) (hf : P.f ≤ A * P.ℓ)
    (hrec : ∀ x x' : Word N, x ≠ x' →
      1 - ε / 4 ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (htape : P.test.tape ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))
    (hlast : Nat.clog 2 (P.test.last + 1) ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2))) :
    (∀ z i, (P.batches T).protocol.SecuresWith z i (g z) ε (PMF.pure (P.honest T z i))) ∧
    (P.batches T).fixedFields.cost ≤ Nat.card (TwoCopy T) * (1 + P.q + 6 * A + 2 + 2 * K) *
      (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hδ₀ : 0 < P.δ := by rw [hδ]; linarith
  have hδ₁ : P.δ < 1 / 4 := by rw [hδ]; linarith
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  rw [hℓ] at hm hc hf
  have : ∀ c : TwoCopy T, Nonempty (Σ _ : P.Question T c, P.Reply T c) :=
    fun _ => ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  set W := 1 + P.q + 6 * A + 2 + 2 * K with hW
  refine ⟨fun z i => ?_, ?_⟩
  · intro ν
    refine (P.securesWith_honest (T := T) (η := ε / 4) (by linarith) hδ₀.le hδ₁ hrec z i ν).trans ?_
    rw [hδ]
    linarith
  · refine (cost_fixedFields_le _ fun c => (P.fieldWidth_le T c).trans
      (?_ : _ ≤ W * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))).trans_eq
        (mul_assoc _ _ _).symm
    clear hrec herr
    generalize Nat.clog 2 (P.test.last + 1) = a at *
    generalize P.test.tape = τ at *
    rw [hℓ, hW]
    generalize P.q = q at *
    generalize P.m = m at *
    generalize P.c = c at *
    generalize P.f = f at *
    generalize Nat.clog 2 (2 * N) = ℓ at *
    generalize Nat.clog 2 (N + 1) = x at *
    generalize Nat.clog 2 (S + 2) = y at *
    have h₂ : A * ℓ ≤ 2 * A * (x + y) := by
      calc A * ℓ ≤ A * (2 * (x + y)) := Nat.mul_le_mul_left A (by omega)
        _ = 2 * A * (x + y) := by ring
    have h₄ : 1 + q ≤ (1 + q) * (x + y) := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ 1 + q + (2 * A * (x + y) + 2 * A * (x + y) + 2 * A * (x + y)) + 2 * (x + y) +
          (K * (x + y) + K * (x + y)) := by omega
      _ ≤ (1 + q) * (x + y) + (2 * A * (x + y) + 2 * A * (x + y) + 2 * A * (x + y)) +
          2 * (x + y) + (K * (x + y) + K * (x + y)) := by omega
      _ = _ := by ring

end TwoBatches

/-- Theorem 8.8 for two batches with its parameters chosen. -/
theorem exists_twoBatches (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ T q K : ℕ, ∃ (_ : NeZero T) (_ : NeZero q), ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      ∃ (P : TwoBatches N C.eval) (hq : P.q = q),
        have : NeZero P.q := hq ▸ inferInstance
        (∀ z i, (P.batches T).protocol.SecuresWith z i (C.eval z) ε
          (PMF.pure (P.honest T z i))) ∧
        (P.batches T).fixedFields.cost ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨A, hA⟩ := exists_simple_sketch (η := ε / 4) (by linarith) (by linarith)
  have hδ₀ : 0 < ε / 32 := by linarith
  have hδ₁ : ε / 32 < 1 / 4 := by linarith
  obtain ⟨q, K, hq, htest⟩ := exists_tableTest hPCPP (3 * A + 17) hδ₀ hδ₁
  obtain ⟨T, hT, herr⟩ := exists_batchTrials h₀ hq
  have hT' : NeZero T := ⟨by omega⟩
  have hq' : NeZero q := ⟨by omega⟩
  refine ⟨T, q, Nat.card (TwoCopy T) * (1 + q + 6 * A + 2 + 2 * K), hT', hq', fun {N} _ C => ?_⟩
  have hN : 1 ≤ N := NeZero.one_le
  obtain ⟨m, c, f, hm, hc, hf, S, hS, hrec⟩ := hA N hN
  obtain ⟨E⟩ := nonempty_rowCode (k := 1 + 0 + (c + f + f)) (by omega)
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  have hcard : Fintype.card (Word m × Word (Nat.clog 2 (2 * N))) ≤
      2 ^ (m + Nat.clog 2 (2 * N)) := by
    rw [Fintype.card_prod, pow_add]
    simp
  obtain ⟨Q, htape, hlast⟩ := htest E hS.maskRawZero hN (Nat.zero_le _)
    (by nlinarith) (by nlinarith) (by nlinarith) hcard C
  let P : TwoBatches N C.eval := ⟨S, E, Q⟩
  have : NeZero P.q := hq'
  exact ⟨P, rfl, P.guarantees T h₀ h₁ herr rfl rfl hm hc hf hrec htape hlast⟩

/-- **Theorem 8.8**, the upper bound for two batches. "For fixed `0<ε<1/2`" the protocol with two
batches of private questions attains (2.2) for any problem decided by a circuit of size `S` on `N`
bits with `O_ε(log(N+S+2))` bits. "The number of copies depends only on `ε`." For polynomial-size
circuits this is `O(log N)`. -/
theorem two_batches (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (n : ℕ) (K : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ P : Batches N 2, Nat.card P.Copy = n ∧ P.protocol.Correct f ε ∧
        (P.fixedFields.cost : ℝ) ≤ K * logb 2 (N + C.size + 2) := by
  obtain ⟨T, q, K, hT, hq, h⟩ := exists_twoBatches hPCPP h₀ h₁
  refine ⟨Nat.card (TwoCopy T), K * 4, fun {N} hN f C hC => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, rfl, hP, hcost⟩ := h C
  refine ⟨P.batches T, rfl, Protocol.correct_of_securesWith hC fun z i => ⟨_, hP z i⟩, ?_⟩
  refine (Nat.cast_le.mpr hcost).trans ?_
  have h₂ := clog_succ_le_logb hN
  have h₃ := clog_le_logb_add_two (S := C.size)
  have h₄ : logb 2 ((N : ℝ) + 1) ≤ logb 2 (N + C.size + 2) :=
    logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [(Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size)])
  have h₅ : logb 2 ((C.size : ℝ) + 2) ≤ logb 2 (N + C.size + 2) :=
    logb_le_logb_of_le one_lt_two (by positivity)
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end TrulyConcurrentDebate
