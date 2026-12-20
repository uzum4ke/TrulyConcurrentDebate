module

public import TrulyConcurrentDebate.TwoStage
public import TrulyConcurrentDebate.CircuitTest
public import TrulyConcurrentDebate.RoundCount

/-!
# The cost of the local debates

The choice of parameters in Theorem 6.4 and the number of bits. The estimates of the test and of the
field widths are shared with Theorem 7.2.

Logarithms in bounds are written as `Nat.clog 2 (N + 1)` and `Nat.clog 2 (S + 2)` until the final
statements, where they become real logarithms.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Real

/-! ### Field widths -/

section Widths

theorem fieldWidth_le_of_card_le {α : Type*} {k : ℕ} (h : Nat.card α ≤ 2 ^ k) :
    fieldWidth α ≤ k := Nat.clog_le_of_le_pow h

theorem fieldWidth_prod_le (α β : Type*) [Finite α] [Finite β] :
    fieldWidth (α × β) ≤ fieldWidth α + fieldWidth β := by
  refine fieldWidth_le_of_card_le ?_
  rw [Nat.card_prod, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.le_pow_clog one_lt_two _)

@[simp] theorem fieldWidth_word (k : ℕ) : fieldWidth (Word k) = k := by
  rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.clog_pow 2 k one_lt_two

@[simp] theorem fieldWidth_fin (k : ℕ) : fieldWidth (Fin k) = Nat.clog 2 k := by
  rw [fieldWidth, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem fieldWidth_blocks_le (ℓ f : ℕ) : fieldWidth (Fin ℓ → Word f) ≤ ℓ * f := by
  refine fieldWidth_le_of_card_le (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- Fixed fields cost at most the number of events times the largest width. -/
theorem cost_fixedFields_le {E : Type} [Finite E] (M : E → Type) [∀ e, Finite (M e)]
    [∀ e, Nonempty (M e)] {W : ℕ} (h : ∀ e, fieldWidth (M e) ≤ W) :
    (Encoding.fixedFields M).cost ≤ Nat.card E * W := by
  have := Fintype.ofFinite E
  rw [Encoding.cost_fixedFields, Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun e _ => h e

end Widths

/-! ### Logarithms -/

section Logs

theorem one_le_clog_succ {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Nat.clog 2 (N + 1) :=
  Nat.clog_pos one_lt_two (by omega)

theorem clog_two_mul_le {N : ℕ} : Nat.clog 2 (2 * N) ≤ 2 * Nat.clog 2 (N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine Nat.clog_le_of_le_pow ?_
    have h₁ := one_le_clog_succ hN
    have h₂ : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog one_lt_two _
    have h₃ : 2 ≤ 2 ^ Nat.clog 2 (N + 1) := le_self_pow₀ one_le_two (by omega)
    rw [two_mul (Nat.clog _ _), pow_add]
    exact Nat.mul_le_mul h₃ (by omega)

/-- The logarithm of the description length of the circuit in Lemma 5.2. -/
theorem clog_description_le {N S L K c : ℕ} (hN : 1 ≤ N) (hL : L ≤ (N + 1) ^ c)
    (hK : K ≤ (N + 1) ^ c + 2 * S) :
    Nat.clog 2 (L + K + 2) ≤ (c + 2) * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)) := by
  have hS : S + 2 ≤ 2 ^ Nat.clog 2 (S + 2) := Nat.le_pow_clog one_lt_two _
  have hN' : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog one_lt_two _
  have h₁ := one_le_clog_succ hN
  have hpow : (N + 1) ^ c ≤ 2 ^ (c * Nat.clog 2 (N + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hN' c
  generalize Nat.clog 2 (N + 1) = a at *
  generalize Nat.clog 2 (S + 2) = b at *
  have hone : 1 ≤ 2 ^ (c * a) := Nat.one_le_two_pow
  refine Nat.clog_le_of_le_pow ?_
  calc L + K + 2 ≤ 2 ^ (c * a) * 2 ^ b * 2 ^ 2 := by nlinarith
    _ = 2 ^ (c * a + b + 2) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ ((c + 2) * (a + b)) := Nat.pow_le_pow_right two_pos (by nlinarith)

theorem clog_pow_le (n c : ℕ) : Nat.clog 2 (n ^ c) ≤ c * Nat.clog 2 n := by
  refine Nat.clog_le_of_le_pow ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) c

theorem clog_succ_le_logb {N : ℕ} (hN : 1 ≤ N) :
    (Nat.clog 2 (N + 1) : ℝ) ≤ 2 * logb 2 (N + 1) := by
  have h₁ := clog_le_logb_add_one (K := N + 1) (by omega)
  have h₂ : 1 ≤ logb 2 ((N + 1 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one]
    exact_mod_cast Nat.succ_le_succ hN
  push_cast at h₁ h₂
  linarith

end Logs

/-! ### The test for a table format -/

/-- Proposition 5.3 applied to the circuit of Lemma 5.2. The number `q` of probes depends on `δ`,
and the constant `K` on `δ` and on the bound `A` for the parameters of the sketch. -/
theorem exists_tableTest (hPCPP : StrongCanonicalPCPP) (A : ℕ) {δ : ℝ} (h₀ : 0 < δ)
    (h₁ : δ < 1 / 4) : ∃ q K : ℕ, 1 ≤ q ∧ ∀ {N m n d τ : ℕ} {T : Type} [Fintype T] [Nonempty T]
      (E : RowCode (1 + m + n)) {raw : Word m → T → Word N → Word n} (_ : SimpleFields raw d),
        1 ≤ N → m ≤ A * Nat.clog 2 (2 * N) → n ≤ A * Nat.clog 2 (2 * N) ^ 2 →
          d ≤ A * Nat.clog 2 (2 * N) → τ ≤ A * Nat.clog 2 (2 * N) → Fintype.card T ≤ 2 ^ τ →
            ∀ C : Circuit N, ∃ Q : ProximityTest (T × Place (1 + m + n))
              (ValidTable E raw C.eval) δ q,
                Q.tape ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) ∧
                  Nat.clog 2 (Q.last + 1) ≤
                    K * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  classical
  obtain ⟨q, c, hq, htest⟩ := exists_proximityTest hPCPP h₀ h₁
  obtain ⟨c', hc'⟩ := exists_recogniser A
  refine ⟨q, c * (c' + 2), hq, ?_⟩
  intro N m n d τ T _ _ E raw hraw hN hm hn hd hτ hT C
  obtain ⟨hcard, hcircuit⟩ := hc' E hraw hN hm hn hd hτ hT
  let e := Fintype.equivFin (T × Place (1 + m + n))
  obtain ⟨K, hK, heval⟩ := hcircuit e C
  obtain ⟨Q, htape, hlast⟩ := htest _ K
  have hM := clog_description_le hN hcard hK
  refine ⟨Q.congr e fun W => by rw [heval, decide_eq_true_iff], ?_, ?_⟩
  · exact (htape.trans (Nat.mul_le_mul_left c hM)).trans_eq (mul_assoc _ _ _).symm
  · refine ((Nat.clog_mono_right 2 hlast).trans ((clog_pow_le _ c).trans
      (Nat.mul_le_mul_left c hM))).trans_eq (mul_assoc _ _ _).symm

/-- "A multiple of three `T ≥ 18/(αε)`", for `α = 1/(2q)`. Then the last term of (6.3) is "at most
`ε/(2e)`", and so at most `ε/4`. -/
theorem exists_trials {ε : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 1 ≤ q) : ∃ M : ℕ, 1 ≤ M ∧
    9 / (exp 1 * (1 / (2 * q)) * (3 * M : ℕ)) ≤ ε / (2 * exp 1) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (18 / (1 / (2 * q) * ε))
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have he := exp_pos 1
  have hα : (0 : ℝ) < 1 / (2 * q) := by positivity
  generalize (1 : ℝ) / (2 * q) = α at *
  have hpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  refine ⟨M, Nat.cast_pos.mp hpos, ?_⟩
  rw [div_le_iff₀ (by positivity)] at hM
  rw [div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
  push_cast
  have : 9 * 2 ≤ ε * (α * (3 * M)) := by nlinarith [mul_pos hα hε]
  nlinarith [mul_le_mul_of_nonneg_right this he.le]

/-! ### Theorem 6.4 -/

namespace TwoStage

/-- The number of bits of any report of Construction 6.2. -/
theorem fieldWidth_report_le {N : ℕ} {g : Word N → Bool} (P : TwoStage N g) (M : ℕ) [NeZero M]
    [NeZero P.q] (e : twoStageOrder M) : fieldWidth (P.Report M e) ≤
      fieldWidth (Header M P.q) + P.m + Nat.clog 2 (P.test.last + 1) + P.test.tape +
        (P.c + P.ℓ * P.f) + 1 + P.q := by
  have h₁ : fieldWidth (Word P.c × (Fin P.ℓ → Word P.f)) ≤ P.c + P.ℓ * P.f :=
    (fieldWidth_prod_le _ _).trans
      (Nat.add_le_add (fieldWidth_word _).le (fieldWidth_blocks_le _ _))
  have h₂ : fieldWidth (Fin (P.test.last + 1)) = Nat.clog 2 (P.test.last + 1) := fieldWidth_fin _
  have h₃ : fieldWidth (Word P.test.tape) = P.test.tape := fieldWidth_word _
  have h₄ : fieldWidth (Word P.m) = P.m := fieldWidth_word _
  have h₅ : fieldWidth (Word P.q) = P.q := fieldWidth_word _
  rcases e with i | ⟨i, t, _ | _ | _⟩ | ⟨i, t, _ | _ | _⟩
  · change fieldWidth (Header M P.q) ≤ _
    omega
  · change fieldWidth (Word P.m) ≤ _
    omega
  · change fieldWidth (Fin (P.test.last + 1)) ≤ _
    omega
  · change fieldWidth (Word P.test.tape) ≤ _
    omega
  · change fieldWidth (Word P.c × (Fin P.ℓ → Word P.f)) ≤ _
    omega
  · change fieldWidth Bool ≤ _
    rw [fieldWidth_bool]
    omega
  · change fieldWidth (Word P.q) ≤ _
    omega

end TwoStage

namespace TwoStage

/-- The guarantees of Theorem 6.4 for a protocol with the parameters chosen in its proof. The
sketch and the fields have `O(ℓ)` bits, `δ = ε/32`, the sketch errs with probability at most
`ε/4`, and the test has tapes and addresses of `O(log(N+1) + log(S+2))` bits. -/
theorem guarantees {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {M A K S N : ℕ} [NeZero M] [NeZero N]
    {g : Word N → Bool} (P : TwoStage N g) [NeZero P.q]
    (herr : 9 / (exp 1 * (1 / (2 * P.q)) * (3 * M : ℕ)) ≤ ε / (2 * exp 1))
    (hδ : P.δ = ε / 32) (hℓ : P.ℓ = Nat.clog 2 (2 * N)) (hm : P.m ≤ A * P.ℓ) (hc : P.c ≤ A * P.ℓ)
    (hf : P.f ≤ A * P.ℓ) (hrec : ∀ x x' : Word N, x ≠ x' →
      1 - ε / 4 ≤ Pr (uniform (Word P.m)) {v | P.sketch.Recovers v x x'})
    (htape : P.test.tape ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)))
    (hlast : Nat.clog 2 (P.test.last + 1) ≤ K * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2))) :
    (∀ z i, ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (g z) ε
      (P.policy M z i)) ∧
    (P.debate M).fixedFields.cost ≤
      Nat.card (twoStageOrder M) * (fieldWidth (Header M P.q) + 8 * A + 2 * K + 1 + P.q) *
        (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (S + 2)) ∧
    ∀ i t k, fieldWidth (P.Report M (.ask i t k)) ≤
      Nat.card (twoStageOrder M) * (fieldWidth (Header M P.q) + 8 * A + 2 * K + 1 + P.q) *
        (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)) := by
  have hN : 1 ≤ N := NeZero.one_le
  have hδ₀ : 0 < P.δ := by rw [hδ]; linarith
  have hδ₁ : P.δ < 1 / 4 := by rw [hδ]; linarith
  have hq : 1 ≤ P.q := NeZero.one_le
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  rw [hℓ] at hm hc hf
  set W := fieldWidth (Header M P.q) + 8 * A + 2 * K + 1 + P.q with hW
  refine ⟨fun z i => ?_, ?_, fun i t k => ?_⟩
  · intro ν
    refine (P.securesWith_policy (η := ε / 4) (by linarith) hδ₀.le hδ₁ hrec z i ν).trans ?_
    rw [hδ]
    have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have : ε / (2 * exp 1) ≤ ε / 4 := div_le_div_of_nonneg_left h₀.le (by norm_num) (by linarith)
    linarith
  · refine (cost_fixedFields_le _ fun e => (P.fieldWidth_report_le M e).trans
      (?_ : _ ≤ W * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (S + 2)))).trans_eq
        (mul_assoc _ _ _).symm
    clear hrec herr
    generalize Nat.clog 2 (P.test.last + 1) = a at *
    generalize P.test.tape = τ at *
    rw [hℓ, hW]
    generalize fieldWidth (Header M P.q) = H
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
    have h₄ : H + 1 + q ≤ (H + 1 + q) * (x ^ 2 + y) := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ H + 2 * A * x ^ 2 + K * (x ^ 2 + y) + K * (x ^ 2 + y) +
          (2 * A * x ^ 2 + 4 * A * x ^ 2) + 1 + q := by omega
      _ = H + 1 + q + 8 * A * x ^ 2 + 2 * K * (x ^ 2 + y) := by ring
      _ ≤ (H + 1 + q) * (x ^ 2 + y) + 8 * A * (x ^ 2 + y) + 2 * K * (x ^ 2 + y) :=
          Nat.add_le_add_right (Nat.add_le_add h₄ (Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by ring
  · have hcard : 1 ≤ Nat.card (twoStageOrder M) := by rw [card_twoStageOrder]; omega
    have hm' : P.m ≤ 2 * A * (Nat.clog 2 (N + 1) + Nat.clog 2 (S + 2)) := by
      calc P.m ≤ A * (2 * Nat.clog 2 (N + 1)) := hm.trans (Nat.mul_le_mul_left A hℓ')
        _ = 2 * A * Nat.clog 2 (N + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hW' : ∀ s, (2 * A + K) * s ≤ Nat.card (twoStageOrder M) * W * s := fun s =>
      Nat.mul_le_mul_right s ((show 2 * A + K ≤ W by omega).trans
        (Nat.le_mul_of_pos_left W hcard))
    refine le_trans ?_ (hW' _)
    rw [add_mul]
    cases k with
    | seed => exact (fieldWidth_word P.m).trans_le (hm'.trans (Nat.le_add_right _ _))
    | address => exact (fieldWidth_fin _).trans_le (hlast.trans (Nat.le_add_left _ _))
    | tape => exact (fieldWidth_word P.test.tape).trans_le (htape.trans (Nat.le_add_left _ _))

end TwoStage

/-- **Theorem 6.4** with its parameters chosen. The number `3M` of trials, and so the order, depends
on `ε` alone. The policies are the honest policies of §6 for the circuit `C`. Each question has
`O_ε(log(N+1) + log(S+2))` bits. -/
theorem exists_twoStage (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ M q K : ℕ, ∃ (_ : NeZero M) (_ : NeZero q), ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      ∃ (P : TwoStage N C.eval) (hq : P.q = q),
        have : NeZero P.q := hq ▸ inferInstance
        (∀ z i, ((P.debate M).protocol P.judge.toRandom).SecuresWith z i (C.eval z) ε
          (P.policy M z i)) ∧
        (P.debate M).fixedFields.cost ≤
          K * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (C.size + 2)) ∧
        ∀ i t k, fieldWidth (P.Report M (.ask i t k)) ≤
          K * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  obtain ⟨A, hA⟩ := exists_simple_sketch (η := ε / 4) (by linarith) (by linarith)
  have hδ₀ : 0 < ε / 32 := by linarith
  have hδ₁ : ε / 32 < 1 / 4 := by linarith
  obtain ⟨q, K, hq, htest⟩ := exists_tableTest hPCPP (2 * A + 15) hδ₀ hδ₁
  obtain ⟨M, hM, herr⟩ := exists_trials h₀ hq
  have hM' : NeZero M := ⟨by omega⟩
  have hq' : NeZero q := ⟨by omega⟩
  refine ⟨M, q, Nat.card (twoStageOrder M) * (fieldWidth (Header M q) + 8 * A + 2 * K + 1 + q),
    hM', hq', fun {N} _ C => ?_⟩
  have hN : 1 ≤ N := NeZero.one_le
  obtain ⟨m, c, f, hm, hc, hf, S, hS, hrec⟩ := hA N hN
  obtain ⟨E⟩ := nonempty_rowCode (k := 1 + m + (c + Nat.clog 2 (2 * N) * f)) (by omega)
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  have hℓ' := clog_two_mul_le (N := N)
  have hN' := one_le_clog_succ hN
  obtain ⟨Q, htape, hlast⟩ := htest (τ := m) E hS.allRaw hN (hm.trans (by nlinarith))
    (by nlinarith) (by nlinarith) (hm.trans (by nlinarith)) (by simp) C
  let P : TwoStage N C.eval := ⟨S, E, Q⟩
  have : NeZero P.q := hq'
  exact ⟨P, rfl, P.guarantees h₀ h₁ herr rfl rfl hm hc hf hrec htape hlast⟩

/-- The public circuit computes the decision on the promise. "For a promise problem take any circuit
agreeing with the decision on the promise and use its total extension throughout the construction."
-/
def Circuit.Decides {N : ℕ} (C : Circuit N) (f : Problem N) : Prop :=
  ∀ z : f.promise, C.eval z = f.decision z

/-- The total extension of the decision by the circuit can replace it. -/
theorem Protocol.correct_of_securesWith {N : ℕ} {P : Protocol N} {f : Problem N} {C : Circuit N}
    (hC : C.Decides f) {ε : ℝ}
    (h : ∀ z i, ∃ μ, P.SecuresWith z i (C.eval z) ε μ) : P.Correct f ε := fun z i => by
  obtain ⟨μ, hμ⟩ := h z i
  exact ⟨μ, hC z ▸ hμ⟩

theorem clog_le_logb_add_two {S : ℕ} : (Nat.clog 2 (S + 2) : ℝ) ≤ 2 * logb 2 (S + 2) := by
  have := clog_succ_le_logb (N := S + 1) (by omega)
  push_cast at this
  rwa [show (S : ℝ) + 1 + 1 = S + 2 by ring] at this

/-- **Theorem 6.4** (two stages with full causal pasts). "For fixed `0 < ε < 1/2` and a Boolean
circuit of size `S` on `N` bits, Construction 6.2 attains (2.2) with at most one trusted read and
`B = O_ε(log²(N+1) + log(S+2))`. It uses `6T` two-event chains and two isolated headers, where `T`
depends only on `ε`." The order is `twoStageOrder M` with `T = 3M`, every reply discloses its full
past, and every report is sent in a field of fixed width. -/
theorem two_stages (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ M ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (f : Problem N) (C : Circuit N), C.Decides f →
      ∃ (R : twoStageOrder M → Type) (_ : ∀ e, Finite (R e)) (_ : ∀ e, Nonempty (R e))
        (J : Judge (Debate.fullDisclosure (twoStageOrder M) R).Transcript N),
          ((Debate.fullDisclosure (twoStageOrder M) R).protocol J.toRandom).Correct f ε ∧
          ((Debate.fullDisclosure (twoStageOrder M) R).fixedFields.cost : ℝ) ≤
            K * (logb 2 (N + 1) ^ 2 + logb 2 (C.size + 2)) := by
  obtain ⟨M, q, K, hM, hq, h⟩ := exists_twoStage hPCPP h₀ h₁
  refine ⟨M, K * 4, NeZero.one_le, fun {N} hN f C hC => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, rfl, hP, hcost, -⟩ := h C
  refine ⟨P.Report M, inferInstance, inferInstance, P.judge,
    Protocol.correct_of_securesWith hC fun z i => ⟨_, hP z i⟩, ?_⟩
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

end TrulyConcurrentDebate
