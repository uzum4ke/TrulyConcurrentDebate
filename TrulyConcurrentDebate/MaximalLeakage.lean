module

public import TrulyConcurrentDebate.OpeningLeakage

/-!
# Maximal leakage

The remark before Proposition 8.6: "Equivalently, `log L_i` is the maximal leakage in bits from the
record to the openings under any distribution with support `𝒵_i`", citing Theorem 1 of Issa, Wagner
and Kamath, *An operational approach to information leakage* (2020).

Their Definition 1 is the maximal leakage from `X` to `Y`,
`L(X → Y) = sup log (Pr[U = Û] / max_u P_U(u))`, where the supremum is over all `U` and `Û` on
finite sets that form a Markov chain `U − X − Y − Û`. Their Theorem 1 says that on finite alphabets
`L(X → Y) = log ∑_y max_{x : P_X(x) > 0} P_{Y|X}(y|x)`. Both are proved here (`maximalLeakage`,
`maximalLeakage_eq`), and the supremum is attained.

* The upper bound averages: the guess is right with probability
  `∑_y ∑_u P(Û = u | y) ∑_x P(x) P(u | x) P(y | x) ≤ max_u P_U(u) ∑_y max_x P(y | x)`.
* For the lower bound, `U` has `M` values of mass `1/M` each. Each record `x` owns one of them, and
  `Û` names the value owned by a record that maximises `P(y | x)`. Issa et al. reach the supremum
  through a sequence of such constructions. Here one `M` with `M · P_X(x) ≥ 1` on the support gives
  it exactly.
-/

@[expose] public section

open Real (logb)

namespace TrulyConcurrentDebate

namespace Leakage

variable {X Y U : Type}

/-- `Pr[U = Û]` for the Markov chain `U − X − Y − Û`: `X` is drawn from `π`, then `U` from `k X`
and `Y` from `κ X` independently, and then `Û` from `e Y`. -/
noncomputable def guess (π : PMF X) (κ : X → PMF Y) (k : X → PMF U) (e : Y → PMF U) : ℝ :=
  expect π fun x => expect (k x) fun u => expect (κ x) fun y => (e y u).toReal

/-- `max_u P_U(u)`. -/
noncomputable def maxMass (π : PMF X) (k : X → PMF U) : ℝ :=
  ⨆ u, ((π.bind k) u).toReal

/-- The values `log (Pr[U = Û] / max_u P_U(u))` over all Markov chains `U − X − Y − Û` with `U`
finite. -/
def gains (π : PMF X) (κ : X → PMF Y) : Set ℝ :=
  {r | ∃ (U : Type) (_ : Fintype U) (k : X → PMF U) (e : Y → PMF U),
    r = logb 2 (guess π κ k e / maxMass π k)}

end Leakage

/-- **Maximal leakage**, Definition 1 of Issa, Wagner and Kamath, in bits:
`L(X → Y) = sup log (Pr[U = Û] / max_u P_U(u))` over all `U − X − Y − Û`, where `X` has law `π` and
`Y` given `X = x` has law `κ x`. -/
noncomputable def maximalLeakage {X Y : Type} (π : PMF X) (κ : X → PMF Y) : ℝ :=
  sSup (Leakage.gains π κ)

/-- `∑_y max_{x : P_X(x) > 0} P_{Y|X}(y|x)`. -/
noncomputable def leakageSum {X Y : Type} [Fintype Y] (π : PMF X) (κ : X → PMF Y) : ℝ :=
  ∑ y, ⨆ x : {x // π x ≠ 0}, (κ x.val y).toReal

namespace Leakage

variable {X Y U : Type}

theorem le_iSup_support [Finite X] (π : PMF X) (κ : X → PMF Y) {x : X} (hx : π x ≠ 0) (y : Y) :
    (κ x y).toReal ≤ ⨆ x : {x // π x ≠ 0}, (κ x.val y).toReal :=
  le_ciSup (f := fun x : {x // π x ≠ 0} => (κ x.val y).toReal) (Set.finite_range _).bddAbove
    ⟨x, hx⟩

theorem one_le_leakageSum [Finite X] [Fintype Y] (π : PMF X) (κ : X → PMF Y) :
    1 ≤ leakageSum π κ := by
  obtain ⟨x, hx⟩ := π.support_nonempty
  rw [← sum_toReal (κ x)]
  exact Finset.sum_le_sum fun y _ => le_iSup_support π κ hx y

theorem toReal_bind_apply [Finite X] (π : PMF X) (k : X → PMF U) (u : U) :
    ((π.bind k) u).toReal = expect π fun x => (k x u).toReal := by
  have := Fintype.ofFinite X
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ =>
    ENNReal.mul_ne_top (π.apply_ne_top x) ((k x).apply_ne_top u), expect_eq_sum]
  exact Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul

theorem le_maxMass [Finite U] (π : PMF X) (k : X → PMF U) (u : U) :
    ((π.bind k) u).toReal ≤ maxMass π k :=
  le_ciSup (f := fun u => ((π.bind k) u).toReal) (Set.finite_range _).bddAbove u

theorem maxMass_pos [Finite U] (π : PMF X) (k : X → PMF U) : 0 < maxMass π k := by
  obtain ⟨u, hu⟩ := (π.bind k).support_nonempty
  exact (ENNReal.toReal_pos hu ((π.bind k).apply_ne_top u)).trans_le (le_maxMass π k u)

theorem guess_nonneg [Finite X] [Finite Y] [Finite U] (π : PMF X) (κ : X → PMF Y)
    (k : X → PMF U) (e : Y → PMF U) : 0 ≤ guess π κ k e :=
  expect_nonneg _ fun _ => expect_nonneg _ fun _ => expect_nonneg _ fun _ =>
    ENNReal.toReal_nonneg

/-- The upper bound of Theorem 1: `Pr[U = Û] ≤ max_u P_U(u) · ∑_y max_x P(y | x)`. -/
theorem guess_le [Finite X] [Fintype Y] [Finite U] (π : PMF X) (κ : X → PMF Y) (k : X → PMF U)
    (e : Y → PMF U) : guess π κ k e ≤ maxMass π k * leakageSum π κ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite U
  set m : Y → ℝ := fun y => ⨆ x : {x // π x ≠ 0}, (κ x.val y).toReal
  have hm (y : Y) : 0 ≤ m y := by
    obtain ⟨x, hx⟩ := π.support_nonempty
    exact ENNReal.toReal_nonneg.trans (le_iSup_support π κ hx y)
  set h : U → ℝ := fun u => ∑ y, m y * (e y u).toReal
  have hh (u : U) : 0 ≤ h u := Finset.sum_nonneg fun y _ => mul_nonneg (hm y) ENNReal.toReal_nonneg
  have step₁ : guess π κ k e ≤ expect π fun x => expect (k x) h := by
    unfold guess
    rw [expect_eq_sum, expect_eq_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : π x = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left (expect_mono _ fun u => ?_) ENNReal.toReal_nonneg
    rw [expect_eq_sum]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (le_iSup_support π κ hx y) ENNReal.toReal_nonneg
  have step₂ : expect (π.bind k) h ≤ maxMass π k * ∑ u, h u := by
    rw [expect_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (le_maxMass π k u) (hh u)
  have step₃ : ∑ u, h u = leakageSum π κ := by
    simp only [h, leakageSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_toReal, mul_one]
  calc guess π κ k e ≤ expect π fun x => expect (k x) h := step₁
    _ = expect (π.bind k) h := (expect_bind π k h).symm
    _ ≤ maxMass π k * ∑ u, h u := step₂
    _ = maxMass π k * leakageSum π κ := by rw [step₃]

theorem logb_le [Finite X] [Fintype Y] [Finite U] (π : PMF X) (κ : X → PMF Y) (k : X → PMF U)
    (e : Y → PMF U) : logb 2 (guess π κ k e / maxMass π k) ≤ logb 2 (leakageSum π κ) := by
  have hM := maxMass_pos π k
  have hL := one_le_leakageSum π κ
  have hle : guess π κ k e / maxMass π k ≤ leakageSum π κ := by
    rw [div_le_iff₀ hM, mul_comm]
    exact guess_le π κ k e
  rcases (div_nonneg (guess_nonneg π κ k e) hM.le).eq_or_lt with h | h
  · rw [← h, Real.logb_zero]
    exact Real.logb_nonneg one_lt_two hL
  · exact Real.logb_le_logb_of_le one_lt_two h hle

/-! ### The lower bound -/

/-- The law on a finite type with given nonnegative masses that add up to one. -/
noncomputable def ofMasses [Fintype U] (r : U → ℝ) (h₀ : ∀ u, 0 ≤ r u) (h₁ : ∑ u, r u = 1) :
    PMF U :=
  PMF.ofFintype (fun u => ENNReal.ofReal (r u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ => h₀ u, h₁, ENNReal.ofReal_one])

theorem toReal_ofMasses [Fintype U] (r : U → ℝ) (h₀ : ∀ u, 0 ≤ r u) (h₁ : ∑ u, r u = 1)
    (u : U) : (ofMasses r h₀ h₁ u).toReal = r u := by
  rw [ofMasses, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h₀ u)]

/-- A number `M` of values with `M · P_X(x) ≥ 1` on the support and more values than records in
the support. -/
theorem exists_size [Fintype X] (π : PMF X) :
    ∃ M : ℕ, (∀ x, π x ≠ 0 → 1 ≤ M * (π x).toReal) ∧
      (Finset.univ.filter fun x => π x ≠ 0).card < M := by
  classical
  set S := Finset.univ.filter fun x => π x ≠ 0
  have hp (x : X) (hx : x ∈ S) : 0 < (π x).toReal :=
    ENNReal.toReal_pos (Finset.mem_filter.mp hx).2 (π.apply_ne_top x)
  have hp₁ (x : X) : (π x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact π.coe_le_one x)
  set A := ∑ x ∈ S, 1 / (π x).toReal
  have hA (x : X) (hx : x ∈ S) : 1 / (π x).toReal ≤ A :=
    Finset.single_le_sum (f := fun x => 1 / (π x).toReal)
      (fun x hx => (one_div_pos.mpr (hp x hx)).le) hx
  have hcard : (S.card : ℝ) ≤ A := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_le_sum fun x hx => by
      rw [le_div_iff₀ (hp x hx), one_mul]
      exact hp₁ x
  have hceil := Nat.le_ceil A
  refine ⟨⌈A⌉₊ + 1, fun x hx => ?_, ?_⟩
  · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    have h₁ := hA x hxS
    have : (1 : ℝ) / (π x).toReal ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    rwa [div_le_iff₀ (hp x hxS)] at this
  · have : (S.card : ℝ) < ((⌈A⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **Theorem 1** of Issa et al., the lower bound: some Markov chain attains
`Pr[U = Û] / max_u P_U(u) = ∑_y max_x P(y | x)`. -/
theorem exists_eq [Finite X] [Fintype Y] (π : PMF X) (κ : X → PMF Y) :
    ∃ (U : Type) (_ : Fintype U) (k : X → PMF U) (e : Y → PMF U),
      guess π κ k e / maxMass π k = leakageSum π κ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨M, hM, hcard⟩ := exists_size π
  set S := Finset.univ.filter fun x => π x ≠ 0 with hSdef
  set R := M - S.card
  have hR : 0 < R := Nat.sub_pos_of_lt hcard
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt hcard
  have hRM : (R : ℝ) = M - S.card := by rw [Nat.cast_sub hcard.le]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set j₀ : Fin R := ⟨0, hR⟩
  -- The masses of `U` given `X = x`.
  let q : X → ℝ := fun x => 1 / (M * (π x).toReal)
  have hq (x : X) (hx : π x ≠ 0) : 0 ≤ q x ∧ q x ≤ 1 ∧ (π x).toReal * q x = 1 / M := by
    have h₁ := hM x hx
    have h₂ : 0 < (π x).toReal := ENNReal.toReal_pos hx (π.apply_ne_top x)
    refine ⟨by positivity, (div_le_one (by positivity)).mpr h₁, ?_⟩
    simp only [q]
    field_simp
  let mass : X → X ⊕ Fin R → ℝ := fun x u => if π x = 0 then (if u = .inr j₀ then 1 else 0)
    else Sum.elim (fun x' => if x' = x then q x else 0) (fun _ => (1 - q x) / R) u
  have hmass₀ (x : X) (u : X ⊕ Fin R) : 0 ≤ mass x u := by
    by_cases hx : π x = 0
    · simp only [mass, hx, ite_true]
      split_ifs <;> norm_num
    · rcases u with x' | j
      · simp only [mass, hx, ite_false, Sum.elim_inl]
        split_ifs
        · exact (hq x hx).1
        · exact le_rfl
      · simp only [mass, hx, ite_false, Sum.elim_inr]
        exact div_nonneg (by linarith [(hq x hx).2.1]) hRpos.le
  have hmass₁ (x : X) : ∑ u, mass x u = 1 := by
    by_cases hx : π x = 0
    · simp only [mass, hx, ite_true]
      rw [Finset.sum_ite_eq' Finset.univ (Sum.inr j₀) fun _ => (1 : ℝ)]
      simp
    · simp only [mass, hx, ite_false]
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  let k : X → PMF (X ⊕ Fin R) := fun x => ofMasses (mass x) (hmass₀ x) (hmass₁ x)
  have hk (x : X) (u : X ⊕ Fin R) : (k x u).toReal = mass x u := toReal_ofMasses _ _ _ u
  -- `U` has `M` values of mass `1/M`, and the others have mass zero.
  have hinl (x' : X) :
      ((π.bind k) (.inl x')).toReal = if π x' = 0 then 0 else (1 / M : ℝ) := by
    rw [toReal_bind_apply, expect_eq_sum, Finset.sum_eq_single x']
    · rw [hk]
      by_cases hx : π x' = 0
      · simp [hx]
      · simp only [mass, hx, ite_false, Sum.elim_inl, ite_true]
        exact (hq x' hx).2.2
    · intro x _ hx
      rw [hk]
      by_cases h₁ : π x = 0
      · simp [h₁]
      · simp only [mass, h₁, ite_false, Sum.elim_inl, Ne.symm hx, mul_zero]
    · simp
  have hinr (j : Fin R) : ((π.bind k) (.inr j)).toReal = 1 / M := by
    rw [toReal_bind_apply, expect_eq_sum]
    have hterm (x : X) : (π x).toReal * (k x (.inr j)).toReal =
        ((π x).toReal - if π x ≠ 0 then (1 / M : ℝ) else 0) / R := by
      rw [hk]
      by_cases hx : π x = 0
      · simp [hx]
      · simp only [mass, hx, ite_false, Sum.elim_inr, ne_eq, not_false_eq_true, ite_true]
        rw [mul_div_assoc', mul_sub, mul_one, (hq x hx).2.2]
    simp only [hterm]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_toReal π, ← Finset.sum_filter, ← hSdef,
      Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) = M - R := by rw [hRM]; ring
    rw [this]
    field_simp
    ring
  have : Nonempty (X ⊕ Fin R) := ⟨.inr j₀⟩
  have hmax : maxMass π k = 1 / M := by
    refine le_antisymm (ciSup_le fun u => ?_) ((hinr j₀).symm.le.trans (le_maxMass π k _))
    rcases u with x' | j
    · rw [hinl]
      split_ifs
      · positivity
      · exact le_rfl
    · exact (hinr j).le
  -- `Û` names the value owned by a record that maximises `P(y | x)`.
  have hsupp : S.Nonempty := by
    obtain ⟨x, hx⟩ := π.support_nonempty
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  choose xs hxs using fun y : Y => Finset.exists_max_image S (fun x => (κ x y).toReal) hsupp
  have hxs₀ (y : Y) : π (xs y) ≠ 0 := (Finset.mem_filter.mp (hxs y).1).2
  have hxs₁ (y : Y) (x : X) (hx : π x ≠ 0) : (κ x y).toReal ≤ (κ (xs y) y).toReal :=
    (hxs y).2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  let e : Y → PMF (X ⊕ Fin R) := fun y => PMF.pure (.inl (xs y))
  have he (x : X) : (expect (k x) fun u => expect (κ x) fun y => (e y u).toReal) =
      expect (κ x) fun y => mass x (.inl (xs y)) := by
    rw [expect_comm]
    refine congrArg _ (funext fun y => ?_)
    rw [expect_eq_sum, ← hk x (.inl (xs y))]
    simp only [e, PMF.pure_apply]
    rw [Finset.sum_eq_single (.inl (xs y))]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  have hguess : guess π κ k e = 1 / M * ∑ y, (κ (xs y) y).toReal := by
    unfold guess
    simp only [he]
    rw [expect_eq_sum]
    simp only [expect_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (xs y)]
    · simp only [mass, hxs₀ y, ite_false, Sum.elim_inl, ite_true]
      rw [← (hq (xs y) (hxs₀ y)).2.2]
      ring
    · intro x _ hx
      by_cases h₁ : π x = 0
      · simp [h₁]
      · simp only [mass, h₁, ite_false, Sum.elim_inl, Ne.symm hx, mul_zero]
    · simp
  have hsum : leakageSum π κ = ∑ y, (κ (xs y) y).toReal := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have : Nonempty {x // π x ≠ 0} := ⟨⟨xs y, hxs₀ y⟩⟩
    exact le_antisymm (ciSup_le fun x => hxs₁ y x.val x.property)
      (le_iSup_support π κ (hxs₀ y) y)
  refine ⟨X ⊕ Fin R, inferInstance, k, e, ?_⟩
  rw [hguess, hmax, hsum]
  field_simp

/-- **Theorem 1** of Issa et al. for finite alphabets: the maximal leakage is attained, and
`L(X → Y) = log ∑_y max_{x : P_X(x) > 0} P_{Y|X}(y|x)`. -/
theorem isGreatest_gains [Finite X] [Fintype Y] (π : PMF X) (κ : X → PMF Y) :
    IsGreatest (gains π κ) (logb 2 (leakageSum π κ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, k, e, h⟩ := exists_eq π κ
    exact ⟨U, hU, k, e, by rw [h]⟩
  · rintro r ⟨U, hU, k, e, rfl⟩
    exact logb_le π κ k e

end Leakage

/-- **Theorem 1** of Issa, Wagner and Kamath, on finite alphabets:
`L(X → Y) = log ∑_y max_{x : P_X(x) > 0} P_{Y|X}(y|x)`. -/
theorem maximalLeakage_eq {X Y : Type} [Finite X] [Fintype Y] (π : PMF X) (κ : X → PMF Y) :
    maximalLeakage π κ = logb 2 (leakageSum π κ) :=
  (Leakage.isGreatest_gains π κ).csSup_eq

/-- The remark before Proposition 8.6: "Equivalently, `log L_i` is the maximal leakage in bits from
the record to the openings under any distribution with support `𝒵_i`." Here `w` gives the policy of
owner `i` on each record of `Z`, and `π` is any law on `Z` with full support. -/
theorem Debate.maximalLeakage_openingLaw {O : LabelledOrder} (D : Debate O) {Z : Type}
    [Finite Z] {i : Advocate} (w : Z → D.MixedPolicy i) (π : PMF Z) (hπ : ∀ z, π z ≠ 0) :
    maximalLeakage π (fun z => D.openingLaw (w z)) = logb 2 (D.leakage w) := by
  rw [maximalLeakage_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Equiv.subtypeUnivEquiv hπ).iSup_congr fun _ => rfl

end TrulyConcurrentDebate
