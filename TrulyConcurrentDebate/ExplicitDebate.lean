module

public import TrulyConcurrentDebate.TableBits
public import TrulyConcurrentDebate.TwoStageBound
public import TrulyConcurrentDebate.ThreeStage

/-!
# The explicit constructions

Constructions 6.1 and 7.1 with every part given by an algorithm: the sketch computed on bits, the
encoding `revCode`, and the test of Proposition 5.3 applied to the decision on bits of
`TableBits.lean`. Theorems 6.4 and 7.2 hold for these constructions, with the parameters chosen in
their proofs. Proposition 7.3 is about them.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine Real

/-! ### The tests of Proposition 5.3 for the two formats -/

/-- The uniform test for the tables `W^all`, with the circuit as explicit input. -/
abbrev AllTest (R R' D : ℕ) (δ : ℝ) (q : ℕ) :=
  UniformTest (Σ N, Circuit N) (fun K => allLength R R' D K.2.listing.1)
    (fun K y => allValid R R' D K.2.listing y) δ q

/-- The uniform test for the tables `W^mask`. -/
abbrev MaskTest (R R' D : ℕ) (δ : ℝ) (q : ℕ) :=
  UniformTest (Σ N, Circuit N) (fun K => maskLength R R' D K.2.listing.1)
    (fun K y => maskValid R R' D K.2.listing y) δ q

theorem feasible_allLength (R R' D : ℕ) :
    Feasible fun x : Memory × (Σ N, Circuit N) => allLength R R' D x.2.2.listing.1 := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hP := feasible_pow_seedBits hN R D
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => allBits R R' D x.2.2.listing.1)
    (by fun_prop)
  unfold allLength
  fun_prop

theorem feasible_maskLength (R R' D : ℕ) :
    Feasible fun x : Memory × (Σ N, Circuit N) => maskLength R R' D x.2.2.listing.1 := by
  have hN : Feasible fun x : Memory × (Σ N, Circuit N) => x.2.2.listing.1 := by fun_prop
  have hP : Feasible fun x : Memory × (Σ N, Circuit N) =>
      2 ^ (seedBits R D x.2.2.listing.1 + Nat.clog 2 (2 * x.2.2.listing.1)) :=
    Feasible.two_pow (by fun_prop) (m := fun x => (4 * x.2.2.listing.1 + 1) ^ (2 * R) *
      (2 * (D * x.2.2.listing.1) + 1) * (4 * x.2.2.listing.1 + 1)) (by fun_prop)
        fun x => two_pow_maskRows_le R D _
  have hQ := feasible_pow_codeDegree hN R D (n := fun x => maskBits R R' D x.2.2.listing.1)
    (by fun_prop)
  unfold maskLength
  fun_prop

/-- **Proposition 5.3** for the tables `W^all`, with its clauses on polynomial time. -/
theorem exists_allTest (hPCPP : StrongCanonicalPCPP) (R R' D : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) : ∃ q, 1 ≤ q ∧ Nonempty (AllTest R R' D δ q) := by
  have hn : PolyTime fun K : Σ N, Circuit N => allLength R R' D K.2.listing.1 :=
    Feasible.polyTime (feasible_allLength R R' D)
  have h := (feasible_allValid R R' D).comp
    (f := fun x : Memory × ((Σ N, Circuit N) × List Bool) => (x.2.1.2.listing, x.2.2))
    (by fun_prop)
  have hR : PolyTime fun x : (Σ N, Circuit N) × List Bool => allValid R R' D x.1.2.listing x.2 :=
    Feasible.polyTime h
  have hlen : ∀ (K : Σ N, Circuit N) (y : List Bool), allValid R R' D K.2.listing y = true →
      y.length = allLength R R' D K.2.listing.1 := fun _ _ h => length_of_allValid h
  exact exists_uniformTest hPCPP hR hn hlen hδ hδ'

/-- **Proposition 5.3** for the tables `W^mask`, with its clauses on polynomial time. -/
theorem exists_maskTest (hPCPP : StrongCanonicalPCPP) (R R' D : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) : ∃ q, 1 ≤ q ∧ Nonempty (MaskTest R R' D δ q) := by
  have hn : PolyTime fun K : Σ N, Circuit N => maskLength R R' D K.2.listing.1 :=
    Feasible.polyTime (feasible_maskLength R R' D)
  have h := (feasible_maskValid R R' D).comp
    (f := fun x : Memory × ((Σ N, Circuit N) × List Bool) => (x.2.1.2.listing, x.2.2))
    (by fun_prop)
  have hR : PolyTime fun x : (Σ N, Circuit N) × List Bool => maskValid R R' D x.1.2.listing x.2 :=
    Feasible.polyTime h
  have hlen : ∀ (K : Σ N, Circuit N) (y : List Bool), maskValid R R' D K.2.listing y = true →
      y.length = maskLength R R' D K.2.listing.1 := fun _ _ h => length_of_maskValid h
  exact exists_uniformTest hPCPP hR hn hlen hδ hδ'

/-! ### The explicit constructions -/

section Explicit

variable {R R' D q : ℕ} {δ : ℝ} (hR' : 1 ≤ R') (hR : R' ≤ R) (hD : 2 ≤ D)

/-- **Construction 6.1**, explicit. -/
noncomputable def explicitTwoStage (U : AllTest R R' D δ q) {N : ℕ} [NeZero N] (C : Circuit N) :
    TwoStage N C.eval where
  sketch := explicitSketch R R' D N
  code := revCode _ (by omega)
  test := (U.test ⟨N, C⟩).congr (tableEquiv (Equiv.refl _) _) fun W => allValid_iff hR' hR hD C W

/-- **Construction 7.1**, explicit. -/
noncomputable def explicitThreeStage (U : MaskTest R R' D δ q) {N : ℕ} [NeZero N]
    (C : Circuit N) : ThreeStage N C.eval where
  sketch := explicitSketch R R' D N
  code := revCode _ (by omega)
  test := (U.test ⟨N, C⟩).congr (tableEquiv (maskRowEquiv _ _) _) fun W =>
    maskValid_iff hR' hR hD C W

end Explicit

/-! ### The bounds of the test -/

theorem clog_size_circuit_le {N : ℕ} (C : Circuit N) :
    Nat.clog 2 (size (⟨N, C⟩ : Σ N, Circuit N) + 2) ≤
      9 * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  have h₁ := size_circuit_le C
  have h₂ : 2 ≤ (N + C.size + 2) ^ 8 :=
    le_trans (by omega : 2 ≤ N + C.size + 2) (Nat.le_self_pow (by omega) _)
  have h₃ : (N + C.size + 2) ^ 8 * 2 ≤ (N + C.size + 2) ^ 8 * (N + C.size + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsize : size (⟨N, C⟩ : Σ N, Circuit N) + 2 ≤ (N + C.size + 2) ^ 9 := by
    rw [pow_succ]
    generalize (N + C.size + 2) ^ 8 = X at *
    omega
  have ha : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog one_lt_two _
  have hb : C.size + 2 ≤ 2 ^ Nat.clog 2 (C.size + 2) := Nat.le_pow_clog one_lt_two _
  have hsum : N + C.size + 2 ≤ 2 ^ (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
    rw [pow_add]
    calc N + C.size + 2 ≤ (N + 1) * (C.size + 2) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul ha hb
  refine Nat.clog_le_of_le_pow (hsize.trans ?_)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hsum 9

theorem UniformTest.tape_le_circuit {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) {N : ℕ} (C : Circuit N) :
    U.tape ⟨N, C⟩ ≤ U.width * 9 * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  rw [mul_assoc]
  exact (U.tape_le _).trans (Nat.mul_le_mul_left _ (clog_size_circuit_le C))

theorem UniformTest.last_le_circuit {n : (Σ N, Circuit N) → ℕ}
    {Rel : (Σ N, Circuit N) → List Bool → Bool} {δ : ℝ} {q : ℕ}
    (U : UniformTest (Σ N, Circuit N) n Rel δ q) {N : ℕ} (C : Circuit N) :
    Nat.clog 2 (U.last ⟨N, C⟩ + 1) ≤
      U.width * 9 * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) := by
  rw [mul_assoc]
  exact (Nat.clog_mono_right 2 (U.last_le _)).trans ((clog_pow_le _ _).trans
    (Nat.mul_le_mul_left _ (clog_size_circuit_le C)))

/-! ### Theorems 6.4 and 7.2 for the explicit constructions -/

/-- The constants of the explicit sketch for an error `ε`: the parameters `R, R', D` with the bound
`A` of Lemma 4.1, for the error `η = ε/4`. -/
structure ExplicitConstants (ε : ℝ) where
  R : ℕ
  R' : ℕ
  D : ℕ
  A : ℕ
  hR' : 1 ≤ R'
  hR : R' ≤ R
  hD : 2 ≤ D
  bounds : ∀ N : ℕ, [NeZero N] →
    2 * Nat.clog 2 (2 * N) * R + printDegree D N ≤ A * Nat.clog 2 (2 * N) ∧
    R * Nat.clog 2 (2 * N) ≤ A * Nat.clog 2 (2 * N) ∧
    R' * (Nat.clog 2 (N + 1) + Nat.clog 2 (2 * N) + printDegree D N) ≤ A * Nat.clog 2 (2 * N)
  recovers : ∀ N : ℕ, [NeZero N] → ∀ x x' : Word N, x ≠ x' →
    1 - ε / 4 ≤ Pr (uniform _) {v | (explicitSketch R R' D N).Recovers v x x'}

theorem ExplicitConstants.nonempty {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    Nonempty (ExplicitConstants ε) := by
  obtain ⟨R, R', D, A, hR, hR', hD, hspec⟩ := explicitSketch_spec (η := ε / 4) (by linarith)
    (by linarith)
  exact ⟨⟨R, R', D, A, hR', hR, hD, fun N _ => ⟨(hspec N).1, (hspec N).2.1,
    (hspec N).2.2.1⟩, fun N _ => (hspec N).2.2.2.2⟩⟩

/-- The parameters of the explicit Construction 6.1 for an error `ε`, as chosen in the proof of
Theorem 6.4: the sketch, the test of Proposition 5.3 with `δ = ε/32` and `q` queries, and the
number `3M` of trials. -/
structure ExplicitTwoStageParams (ε : ℝ) extends ExplicitConstants ε where
  q : ℕ
  M : ℕ
  hq : NeZero q
  hM : NeZero M
  test : AllTest R R' D (ε / 32) q
  herr : 9 / (exp 1 * (1 / (2 * q)) * (3 * M : ℕ)) ≤ ε / (2 * exp 1)

/-- The parameters of the explicit Construction 7.1 for an error `ε`, as chosen in the proof of
Theorem 7.2. -/
structure ExplicitThreeStageParams (ε : ℝ) extends ExplicitConstants ε where
  q : ℕ
  M : ℕ
  hq : NeZero q
  hM : NeZero M
  test : MaskTest R R' D (ε / 32) q
  herr : 9 / (exp 1 * (1 / (2 * q)) * (3 * M : ℕ)) ≤ ε / (2 * exp 1)

attribute [instance] ExplicitTwoStageParams.hq ExplicitTwoStageParams.hM
  ExplicitThreeStageParams.hq ExplicitThreeStageParams.hM

theorem ExplicitTwoStageParams.nonempty (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : Nonempty (ExplicitTwoStageParams ε) := by
  obtain ⟨E⟩ := ExplicitConstants.nonempty h₀ h₁
  obtain ⟨q, hq, ⟨U⟩⟩ := exists_allTest hPCPP E.R E.R' E.D (δ := ε / 32) (by linarith)
    (by linarith)
  obtain ⟨M, hM, herr⟩ := exists_trials h₀ hq
  exact ⟨{ E with q, M, hq := ⟨by omega⟩, hM := ⟨by omega⟩, test := U, herr }⟩

theorem ExplicitThreeStageParams.nonempty (hPCPP : StrongCanonicalPCPP) {ε : ℝ} (h₀ : 0 < ε)
    (h₁ : ε < 1 / 2) : Nonempty (ExplicitThreeStageParams ε) := by
  obtain ⟨E⟩ := ExplicitConstants.nonempty h₀ h₁
  obtain ⟨q, hq, ⟨U⟩⟩ := exists_maskTest hPCPP E.R E.R' E.D (δ := ε / 32) (by linarith)
    (by linarith)
  obtain ⟨M, hM, herr⟩ := exists_trials h₀ hq
  exact ⟨{ E with q, M, hq := ⟨by omega⟩, hM := ⟨by omega⟩, test := U, herr }⟩

namespace ExplicitTwoStageParams

variable {ε : ℝ} (X : ExplicitTwoStageParams ε)

/-- The explicit Construction 6.1 for the circuit `C`. -/
noncomputable def protocol {N : ℕ} [NeZero N] (C : Circuit N) : TwoStage N C.eval :=
  explicitTwoStage X.hR' X.hR X.hD X.test C

instance {N : ℕ} [NeZero N] (C : Circuit N) : NeZero (X.protocol C).q := X.hq

/-- The constant of Theorem 6.4 for these parameters. -/
noncomputable def constant : ℕ :=
  Nat.card (twoStageOrder X.M) *
    (fieldWidth (Header X.M X.q) + 8 * X.A + 2 * (X.test.width * 9) + 1 + X.q)

/-- **Theorem 6.4** for the explicit Construction 6.1. The policies are the honest policies of §6
for the circuit `C`. -/
theorem guarantees (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {N : ℕ} [NeZero N] (C : Circuit N) :
    (∀ z i, (((X.protocol C).debate X.M).protocol (X.protocol C).judge.toRandom).SecuresWith z i
      (C.eval z) ε ((X.protocol C).policy X.M z i)) ∧
    ((X.protocol C).debate X.M).fixedFields.cost ≤
      X.constant * (Nat.clog 2 (N + 1) ^ 2 + Nat.clog 2 (C.size + 2)) ∧
    ∀ i t k, fieldWidth ((X.protocol C).Report X.M (.ask i t k)) ≤
      X.constant * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) :=
  (X.protocol C).guarantees h₀ h₁ (A := X.A) (K := X.test.width * 9) (S := C.size) X.herr rfl rfl
    (X.bounds N).1 (X.bounds N).2.1 (X.bounds N).2.2 (X.recovers N) (X.test.tape_le_circuit C)
    (X.test.last_le_circuit C)

end ExplicitTwoStageParams

namespace ExplicitThreeStageParams

variable {ε : ℝ} (X : ExplicitThreeStageParams ε)

/-- The explicit Construction 7.1 for the circuit `C`. -/
noncomputable def protocol {N : ℕ} [NeZero N] (C : Circuit N) : ThreeStage N C.eval :=
  explicitThreeStage X.hR' X.hR X.hD X.test C

instance {N : ℕ} [NeZero N] (C : Circuit N) : NeZero (X.protocol C).q := X.hq

/-- The constant of Theorem 7.2 for these parameters. -/
noncomputable def constant : ℕ :=
  Nat.card (threeStageOrder X.M) *
    (fieldWidth (Header X.M X.q) + 6 * X.A + 2 + 2 * (X.test.width * 9) + 1 + X.q)

/-- **Theorem 7.2** for the explicit Construction 7.1. The policies are the honest policies of §7
for the circuit `C`. -/
theorem guarantees (h₀ : 0 < ε) (h₁ : ε < 1 / 2) {N : ℕ} [NeZero N] (C : Circuit N) :
    (∀ z i, (((X.protocol C).debate X.M).protocol (X.protocol C).judge.toRandom).SecuresWith z i
      (C.eval z) ε ((X.protocol C).policy X.M z i)) ∧
    ((X.protocol C).debate X.M).fixedFields.cost ≤
      X.constant * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2)) :=
  (X.protocol C).guarantees h₀ h₁ (A := X.A) (K := X.test.width * 9) (S := C.size) X.herr rfl rfl
    (X.bounds N).1 (X.bounds N).2.1 (X.bounds N).2.2 (X.recovers N) (X.test.tape_le_circuit C)
    (X.test.last_le_circuit C)

end ExplicitThreeStageParams

end TrulyConcurrentDebate
