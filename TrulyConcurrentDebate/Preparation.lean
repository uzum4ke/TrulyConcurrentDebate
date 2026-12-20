module

public import TrulyConcurrentDebate.ExplicitJudge
public import TrulyConcurrentDebate.HonestBits
public import TrulyConcurrentDebate.Machine.Sampling

/-!
# Proposition 7.3

**Proposition 7.3.** "For fixed `ε` the honest plans in both constructions can be prepared in
expected polynomial time in `N+S`. The judge can prepare a public data structure of polynomial size
in polynomial time, independently of the record. Given random access to it, the work per debate,
apart from the one source inspection, is `poly_ε(log(N+S+2))` bit operations and table accesses
with logarithmic addresses."

The constructions are the explicit Constructions 6.1 and 7.1 of `ExplicitDebate.lean`, with all
constants fixed by the parameters `X`, which depend on `ε` only.

* The first claim (`honest_plans`). "Each advocate builds its tables, canonical proofs and answer
  vectors for `z`. Sampling finite menus by rejection from the next power of two takes fewer than
  two attempts in expectation." One randomized program, given the circuit and the record, outputs
  the honest plan written in bits (`encodeMoves`, injective) with exactly the law of the honest
  mixed policy, and its expected number of steps is at most `(N+S+2)^k`. The honest mixed policy of
  Theorems 6.4 and 7.2 is this law read back (`policy_eq_map`).
* The second claim (`polyTime_table`, `polyTime_params`, `length_table_le`, `memory_eq_getD`).
  "For each of polynomially many tapes the judge tabulates the probe addresses and the truth table
  of the predicate on `q` bits, using only the public circuit." The table is a function of the
  circuit alone, and the memory of the judge reads it.
* The third claim (`addrBits_le`, `judge_work`). "An audit needs one lookup, one row encoding and
  constantly many comparisons. For a comparison the judge scans the coarse strings, checks the
  triples in (C.2) and computes the field powers by repeated squaring." One program with random
  access to the table outputs the address to inspect and the verdicts for both values of the
  inspected bit within `c·(⌈log(N+1)⌉ + ⌈log(S+2)⌉ + 1)^k` steps, and the table's addresses have
  `O(log(N+S+2))` bits.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine MeasureTheory
open scoped ENNReal

/-- The input of an advocate, the circuit and the record, has size polynomial in `N+S`. -/
theorem size_record_le {N : ℕ} (C : Circuit N) (z : Word N) :
    size ((⟨N, C⟩ : Σ N, Circuit N), z.list) ≤ (N + C.size + 2) ^ 10 := by
  have h₁ := size_circuit_le C
  rw [size_prod, size_bits, Word.length_list]
  generalize hP : N + C.size + 2 = P at h₁ ⊢
  have hNP : N + 2 ≤ P := by omega
  have h₂ : P ^ 2 ≤ P ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₃ : 4 * N + 2 ≤ P ^ 2 := by nlinarith
  have h₄ : 4 * P ^ 8 ≤ P ^ 10 := by
    have : 4 ≤ P ^ 2 := by nlinarith
    calc 4 * P ^ 8 ≤ P ^ 2 * P ^ 8 := Nat.mul_le_mul_right _ this
      _ = P ^ 10 := by ring
  omega

theorem pow_size_record_le {N : ℕ} (C : Circuit N) (z : Word N) (k : ℕ) :
    (size ((⟨N, C⟩ : Σ N, Circuit N), z.list) + 2) ^ k ≤ (N + C.size + 2) ^ (11 * k) := by
  have h := size_record_le C z
  generalize hP : N + C.size + 2 = P at h ⊢
  have h₁ : 2 ≤ P := by omega
  have h₂ : 2 * P ^ 10 ≤ P ^ 11 :=
    calc 2 * P ^ 10 ≤ P * P ^ 10 := Nat.mul_le_mul_right _ h₁
      _ = P ^ 11 := by ring
  have h₃ : 2 ≤ P ^ 10 := h₁.trans (Nat.le_self_pow (by norm_num) P)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by omega) k

namespace ExplicitTwoStageParams

variable {ε : ℝ} (X : ExplicitTwoStageParams ε)

/-- The law of the honest plan of Construction 6.1 in bits, prepared from the circuit and the
record with free coins and a menu drawn by rejection. -/
noncomputable def planLaw (a : (Σ N, Circuit N) × List Bool) : PMF (List Bool) :=
  (uniform (Word (X.coins a) × Fin (Fintype.card (Menu X.M X.q)))).map
    fun x => X.plan (a, (List.ofFn x.1, x.2.val))

theorem expectedPolyTime_planLaw : ExpectedPolyTime X.planLaw :=
  expectedPolyTime_draw X.polyTime_coins _ X.polyTime_plan

theorem planLaw_eq {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N) :
    X.planLaw (⟨N, C⟩, z.list) = (uniform ((X.protocol C).format.HonestDraw X.M)).map
      fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω) :=
  X.law_plan C z

/-- The honest mixed policy of Theorem 6.4 is the law of the prepared plan, read back. -/
theorem policy_eq_map {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N) :
    ∃ decode : List Bool → (X.protocol C).format.Moves X.M,
      (∀ m, decode (X.encodeMoves C m) = m) ∧ ∀ i,
        (X.protocol C).policy X.M z i =
          (X.planLaw (⟨N, C⟩, z.list)).map fun w => (X.protocol C).plan i (decode w) := by
  have : Nonempty ((X.protocol C).format.Moves X.M) :=
    ⟨(X.protocol C).format.honest z (Classical.arbitrary _)⟩
  refine ⟨Function.invFun (X.encodeMoves C),
    Function.leftInverse_invFun (X.encodeMoves_injective C), fun i => ?_⟩
  rw [X.planLaw_eq C z, PMF.map_comp]
  unfold TwoStage.policy
  refine congrArg (fun f => PMF.map f _) (funext fun ω => ?_)
  simp only [Function.comp_apply,
    Function.leftInverse_invFun (X.encodeMoves_injective C) _]

/-- **Proposition 7.3**, the first claim for Construction 6.1. "For fixed `ε` the honest plans in
both constructions can be prepared in expected polynomial time in `N+S`." -/
theorem honest_plans : ∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (z : Word N) (mem : Memory),
    (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t (enc w)} =
      ((uniform ((X.protocol C).format.HonestDraw X.M)).map
        fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
    ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
      ((N + C.size + 2) ^ k : ℕ) := by
  obtain ⟨p, k, hp⟩ := X.expectedPolyTime_planLaw
  refine ⟨p, 11 * k, fun {N} _ C z mem => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp mem (⟨N, C⟩, z.list)
  refine ⟨fun w => by rw [h₁ w, X.planLaw_eq C z], h₂.trans ?_⟩
  exact_mod_cast pow_size_record_le C z k

/-- **Proposition 7.3** for Construction 6.1: the honest plans in expected polynomial time in
`N+S`; the public data structure, a function of the circuit alone, prepared with the public
parameters in polynomial time, of polynomial size, and read by the judge's memory; its addresses of
`O(log(N+S+2))` bits; and the judge's work per debate, apart from the source inspection, in
`poly(log(N+S+2))` steps. -/
theorem proposition_7_3 :
    (∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N)
      (mem : Memory),
      (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t
          (enc w)} =
        ((uniform ((X.protocol C).format.HonestDraw X.M)).map
          fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
      ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
        ((N + C.size + 2) ^ k : ℕ)) ∧
    PolyTime X.table ∧ PolyTime X.params ∧
    (∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c) ∧
    (∀ {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ),
      X.memory C a = (X.table ⟨N, C⟩).getD a false) ∧
    (∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2))) ∧
    (∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
      (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
      ∃ out : List Bool × Bool × Bool,
        p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
          (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
        value out.1 = ((X.protocol C).judge.address τ).val ∧
        out.2.1 = (X.protocol C).judge.rule τ false ∧
        out.2.2 = (X.protocol C).judge.rule τ true) :=
  ⟨X.honest_plans, X.polyTime_table, X.polyTime_params, X.length_table_le,
    fun C a => X.memory_eq_getD C a, X.addrBits_le, X.judge_work⟩

end ExplicitTwoStageParams

namespace ExplicitThreeStageParams

variable {ε : ℝ} (X : ExplicitThreeStageParams ε)

/-- The law of the honest plan of Construction 7.1 in bits, prepared from the circuit and the
record with free coins and a menu drawn by rejection. -/
noncomputable def planLaw (a : (Σ N, Circuit N) × List Bool) : PMF (List Bool) :=
  (uniform (Word (X.coins a) × Fin (Fintype.card (Menu X.M X.q)))).map
    fun x => X.plan (a, (List.ofFn x.1, x.2.val))

theorem expectedPolyTime_planLaw : ExpectedPolyTime X.planLaw :=
  expectedPolyTime_draw X.polyTime_coins _ X.polyTime_plan

theorem planLaw_eq {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N) :
    X.planLaw (⟨N, C⟩, z.list) = (uniform ((X.protocol C).format.HonestDraw X.M)).map
      fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω) :=
  X.law_plan C z

/-- The honest plan of Construction 7.1 depends on the draw only through the honest moves. -/
theorem _root_.TrulyConcurrentDebate.ThreeStage.honestPlan_congr {N : ℕ} {g : Word N → Bool}
    {P : ThreeStage N g} {M : ℕ} [NeZero M] [NeZero P.q] {z : Word N} {i : Advocate}
    {ω ω' : P.format.HonestDraw M} (h : P.format.honest z ω = P.format.honest z ω') :
    ThreeStage.honestPlan z i ω = ThreeStage.honestPlan z i ω' := by
  unfold ThreeStage.honestPlan
  rw [h]

/-- The honest mixed policy of Theorem 7.2 is the law of the prepared plan, read back: the honest
plan is a function `F` of the honest moves. Their tables have a row `s ++ w` for every seed `s` and
mask `w`, so they hold the replies to every supplied mask. -/
theorem policy_eq_map {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N) :
    ∃ decode : List Bool → (X.protocol C).format.Moves X.M,
      (∀ m, decode (X.encodeMoves C m) = m) ∧ ∀ i,
        ∃ F : (X.protocol C).format.Moves X.M → ((X.protocol C).debate X.M).Plan i,
          (∀ ω, F ((X.protocol C).format.honest z ω) = ThreeStage.honestPlan z i ω) ∧
          (X.protocol C).policy X.M z i = (X.planLaw (⟨N, C⟩, z.list)).map (F ∘ decode) := by
  classical
  have : Nonempty ((X.protocol C).format.Moves X.M) :=
    ⟨(X.protocol C).format.honest z (Classical.arbitrary _)⟩
  refine ⟨Function.invFun (X.encodeMoves C),
    Function.leftInverse_invFun (X.encodeMoves_injective C), fun i => ?_⟩
  let F : (X.protocol C).format.Moves X.M → ((X.protocol C).debate X.M).Plan i := fun m =>
    if h : ∃ ω, (X.protocol C).format.honest z ω = m then ThreeStage.honestPlan z i h.choose
    else ThreeStage.honestPlan z i (Classical.arbitrary _)
  have hF (ω : (X.protocol C).format.HonestDraw X.M) :
      F ((X.protocol C).format.honest z ω) = ThreeStage.honestPlan z i ω := by
    have h : ∃ ω', (X.protocol C).format.honest z ω' = (X.protocol C).format.honest z ω :=
      ⟨ω, rfl⟩
    simp only [F, h, ↓reduceDIte]
    exact ThreeStage.honestPlan_congr h.choose_spec
  refine ⟨F, hF, ?_⟩
  rw [X.planLaw_eq C z, PMF.map_comp]
  unfold ThreeStage.policy
  refine congrArg (fun f => PMF.map f _) (funext fun ω => ?_)
  simp only [Function.comp_apply,
    Function.leftInverse_invFun (X.encodeMoves_injective C) _, hF]

/-- **Proposition 7.3**, the first claim for Construction 7.1. "For fixed `ε` the honest plans in
both constructions can be prepared in expected polynomial time in `N+S`." -/
theorem honest_plans : ∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
    (z : Word N) (mem : Memory),
    (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t (enc w)} =
      ((uniform ((X.protocol C).format.HonestDraw X.M)).map
        fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
    ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
      ((N + C.size + 2) ^ k : ℕ) := by
  obtain ⟨p, k, hp⟩ := X.expectedPolyTime_planLaw
  refine ⟨p, 11 * k, fun {N} _ C z mem => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp mem (⟨N, C⟩, z.list)
  refine ⟨fun w => by rw [h₁ w, X.planLaw_eq C z], h₂.trans ?_⟩
  exact_mod_cast pow_size_record_le C z k

/-- **Proposition 7.3** for Construction 7.1, with the same clauses as for Construction 6.1. -/
theorem proposition_7_3 :
    (∃ (p : Machine.Program) (k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N) (z : Word N)
      (mem : Memory),
      (∀ w, coinLaw {ω | ∃ t, p.Outputs mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω t
          (enc w)} =
        ((uniform ((X.protocol C).format.HonestDraw X.M)).map
          fun ω => X.encodeMoves C ((X.protocol C).format.honest z ω)) w) ∧
      ∫⁻ ω, (p.time mem (enc ((⟨N, C⟩ : Σ N, Circuit N), z.list)) ω : ℝ≥0∞) ∂coinLaw ≤
        ((N + C.size + 2) ^ k : ℕ)) ∧
    PolyTime X.table ∧ PolyTime X.params ∧
    (∃ c, ∀ K, (X.table K).length ≤ (size K + 2) ^ c) ∧
    (∀ {N : ℕ} [NeZero N] (C : Circuit N) (a : ℕ),
      X.memory C a = (X.table ⟨N, C⟩).getD a false) ∧
    (∃ c, ∀ {N : ℕ} [NeZero N] (C : Circuit N),
      addrBitsOf (X.dictParams ⟨N, C⟩) ≤ c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2))) ∧
    (∃ (p : Machine.Program) (c k : ℕ), ∀ {N : ℕ} [NeZero N] (C : Circuit N)
      (τ : ((X.protocol C).debate X.M).Transcript) (ω : Coins),
      ∃ out : List Bool × Bool × Bool,
        p.Outputs (X.memory C) (enc (X.params ⟨N, C⟩, X.view C τ)) ω
          (c * (Nat.clog 2 (N + 1) + Nat.clog 2 (C.size + 2) + 1) ^ k) (enc out) ∧
        value out.1 = ((X.protocol C).judge.address τ).val ∧
        out.2.1 = (X.protocol C).judge.rule τ false ∧
        out.2.2 = (X.protocol C).judge.rule τ true) :=
  ⟨X.honest_plans, X.polyTime_table, X.polyTime_params, X.length_table_le,
    fun C a => X.memory_eq_getD C a, X.addrBits_le, X.judge_work⟩

end ExplicitThreeStageParams

end TrulyConcurrentDebate
