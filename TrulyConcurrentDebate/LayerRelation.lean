module

public import TrulyConcurrentDebate.OneWay

/-!
# Finding a difference between adjacent layers

**Lemma 8.5.** "Let `t=t(n)` be an integer with `min(t,n-t)=Θ(n)`. One party holds a word of weight
`t` on `n` bits and the other a word of weight `t-1`. In either direction, a public-coin one-way
protocol that lets the receiver find a differing coordinate with fixed positive success probability
on every such pair uses `Ω(log^2 n)` bits."

The proof embeds unequal words `x, y` of `h = min(t-1, n-t)` bits as `u=(x,x̄,1,p)` and
`v=(y,ȳ,0,p)` with `p=1^{t-1-h}0^{n-t-h}`, hides the planted coordinate by a common uniform
permutation, and applies the cited bound for the universal relation. The paper averages over the
`d+1` discrepancies of the planted type. Here one other discrepancy of that type suffices: a
transposition with it shows that the planted one is returned with probability at most half that of
a discrepancy.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Real (logb)

variable {n : ℕ}

/-- The words of weight `t` on `n` bits. -/
abbrev Layer (n t : ℕ) := {x : Word n // weight x = t}

/-! ### Permuting the coordinates -/

/-- The word `x` with its coordinates moved by `π`: the entry at `k` moves to `π k`. -/
def permute (π : Equiv.Perm (Fin n)) (x : Word n) : Word n := fun i => x (π.symm i)

@[simp] theorem permute_apply (π : Equiv.Perm (Fin n)) (x : Word n) (k : Fin n) :
    permute π x (π k) = x k := by
  simp [permute]

theorem weight_permute (π : Equiv.Perm (Fin n)) (x : Word n) :
    weight (permute π x) = weight x :=
  Equiv.sum_comp π.symm fun i => (x i).toNat

theorem permute_mul (π σ : Equiv.Perm (Fin n)) (x : Word n) :
    permute (π * σ) x = permute π (permute σ x) := by
  funext i
  simp [permute, Equiv.Perm.mul_def]

/-- A transposition of two equal entries leaves the word unchanged. -/
theorem permute_swap {x : Word n} {k l : Fin n} (h : x k = x l) :
    permute (Equiv.swap k l) x = x := by
  funext i
  simp only [permute, Equiv.symm_swap]
  by_cases hk : i = k
  · subst hk
    rw [Equiv.swap_apply_left, h]
  by_cases hl : i = l
  · subst hl
    rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hk hl]

/-- A word moved by `π`, in its layer. -/
def layerOf {t : ℕ} (π : Equiv.Perm (Fin n)) (w : Word n) (hw : weight w = t) : Layer n t :=
  ⟨permute π w, by rw [weight_permute, hw]⟩

/-! ### Embedding unequal words -/

section Embed

variable {h : ℕ} (a : ℕ)

/-- The entry at `i` of `(x, x̄, b, p)`, where `p` starts with `a` ones and continues with zeros. -/
def embedNat (b : Bool) (x : Word h) (i : ℕ) : Bool :=
  if hi : i < h then x ⟨i, hi⟩
  else if hi' : i < 2 * h then !x ⟨i - h, by omega⟩
  else if i = 2 * h then b
  else decide (i < 2 * h + 1 + a)

variable (n) in
/-- "Form `u=(x,x̄,1,p)`, `v=(y,ȳ,0,p)`, `p=1^{t-1-h}0^{n-t-h}`." Here `b` is the planted bit and
`a` the number of ones of `p`. -/
def embed (b : Bool) (x : Word h) : Word n := fun i => embedNat a b x i

variable {a} {b : Bool} {x : Word h}

theorem embedNat_low {i : ℕ} (hi : i < h) : embedNat a b x i = x ⟨i, hi⟩ := by
  simp [embedNat, hi]

theorem embedNat_mid {i : ℕ} (hi : i < h) : embedNat a b x (h + i) = !x ⟨i, hi⟩ := by
  have h₁ : ¬ h + i < h := by omega
  have h₂ : h + i < 2 * h := by omega
  simp only [embedNat, h₁, h₂, ↓reduceDIte]
  congr 2
  simp

theorem embedNat_planted : embedNat a b x (2 * h) = b := by
  have h₁ : ¬ 2 * h < h ∨ h = 0 := by omega
  rcases h₁ with h₁ | rfl
  · simp [embedNat, h₁]
  · simp [embedNat]

theorem embedNat_high {i : ℕ} (hi : 2 * h < i) : embedNat a b x i = decide (i < 2 * h + 1 + a) := by
  have h₁ : ¬ i < h := by omega
  have h₂ : ¬ i < 2 * h := by omega
  have h₃ : i ≠ 2 * h := by omega
  simp [embedNat, h₁, h₂, h₃]

/-- "The words have the required lengths and weights." -/
theorem weight_embed (hn : 2 * h + 1 + a ≤ n) (b : Bool) (x : Word h) :
    weight (embed n a b x) = h + a + b.toNat := by
  have hsum : weight (embed n a b x) = ∑ i ∈ Finset.range n, (embedNat a b x i).toNat :=
    (Fin.sum_univ_eq_sum_range (fun i => (embedNat a b x i).toNat) n)
  obtain ⟨m, rfl⟩ : ∃ m, n = h + (h + (1 + (a + m))) := ⟨n - (2 * h + 1 + a), by omega⟩
  rw [hsum, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add]
  have h₁₂ : ∑ i ∈ Finset.range h, (embedNat a b x i).toNat +
      ∑ i ∈ Finset.range h, (embedNat a b x (h + i)).toNat = h := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [embedNat_low hi, embedNat_mid hi]
    cases x ⟨i, hi⟩ <;> rfl
  have h₃ : ∑ i ∈ Finset.range 1, (embedNat a b x (h + (h + i))).toNat = b.toNat := by
    rw [Finset.sum_range_one, show h + (h + 0) = 2 * h by omega, embedNat_planted]
  have h₄ : ∑ i ∈ Finset.range a, (embedNat a b x (h + (h + (1 + i)))).toNat = a := by
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [embedNat_high (by omega), decide_eq_true (by omega)]
    rfl
  have h₅ : ∑ i ∈ Finset.range m, (embedNat a b x (h + (h + (1 + (a + i))))).toNat = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [embedNat_high (by omega), decide_eq_false (by omega)]
    rfl
  omega

/-- The coordinate read back in `x`: from the copy of `x`, from the copy of `x̄`, or anything. -/
def decode [NeZero h] (j : Fin n) : Fin h :=
  if hj : j.val < h then ⟨j, hj⟩ else if hj' : j.val < 2 * h then ⟨j - h, by omega⟩ else 0

/-- "Every other discrepancy maps to one between `x` and `y`." -/
theorem ne_of_embed_ne [NeZero h] {b b' : Bool} {x y : Word h} {j : Fin n} (hj : j.val ≠ 2 * h)
    (hne : embed n a b x j ≠ embed n a b' y j) : x (decode j) ≠ y (decode j) := by
  simp only [embed] at hne
  by_cases h₁ : j.val < h
  · rw [embedNat_low h₁, embedNat_low h₁] at hne
    simpa [decode, h₁] using hne
  by_cases h₂ : j.val < 2 * h
  · obtain ⟨i, hi, hji⟩ : ∃ i, i < h ∧ j.val = h + i := ⟨j - h, by omega, by omega⟩
    rw [hji, embedNat_mid hi, embedNat_mid hi] at hne
    have hd : decode j = ⟨i, hi⟩ := by
      simp only [decode, h₁, h₂, ↓reduceDIte]
      ext
      simp only
      omega
    rw [hd]
    simpa using hne
  · have h₃ : 2 * h < j.val := by omega
    rw [embedNat_high h₃, embedNat_high h₃] at hne
    exact (hne rfl).elim

/-- For unequal words there is a discrepancy of the planted type besides the planted one. -/
theorem exists_typed {x y : Word h} (hxy : x ≠ y) (hn : 2 * h + 1 + a ≤ n) (b : Bool) :
    ∃ k : Fin n, k.val ≠ 2 * h ∧ embed n a b x k = b ∧ embed n a (!b) y k = !b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  by_cases hb : x i = b
  · refine ⟨⟨i, by have := i.isLt; omega⟩, by have := i.isLt; simp; omega, ?_, ?_⟩
    · simp only [embed, embedNat_low i.isLt, hb]
    · simp only [embed, embedNat_low i.isLt]
      cases b <;> cases hyi : y i <;> simp_all
  · refine ⟨⟨h + i, by have := i.isLt; omega⟩, by have := i.isLt; simp; omega, ?_, ?_⟩
    · simp only [embed, embedNat_mid i.isLt]
      cases b <;> cases hxi : x i <;> simp_all
    · simp only [embed, embedNat_mid i.isLt]
      cases b <;> cases hxi : x i <;> cases hyi : y i <;> simp_all

end Embed

/-! ### The reduction -/

section Reduction

variable {s s' h a : ℕ} [NeZero h] (P : OneWay (Layer n s) (Layer n s') n) (b : Bool)
  (hs : ∀ x : Word h, weight (embed n a b x) = s)
  (hs' : ∀ y : Word h, weight (embed n a (!b) y) = s')

/-- "Apply a common uniform permutation of the `n` coordinates. Run the proposed protocol with fresh
coins on the permuted words, using only those words and the fresh coins inside the protocol. Undo
the permutation on the returned address." The sender plants `b` and the receiver `!b`. -/
noncomputable def toUR : OneWay (Word h) (Word h) h where
  Coins := Equiv.Perm (Fin n) × P.Coins
  law := (uniform (Equiv.Perm (Fin n))).bind fun π => P.law.map fun c => (π, c)
  Msg := P.Msg
  send ωc x := P.send ωc.2 (layerOf ωc.1 (embed n a b x) (hs x))
  out ωc m y := (P.out ωc.2 m (layerOf ωc.1 (embed n a (!b) y) (hs' y))).map
    fun j => decode (ωc.1.symm j)

theorem bits_toUR : (toUR P b hs hs').bits = P.bits := rfl

theorem Pr_toUR_output (x y : Word h) (S : Set (Fin h)) :
    Pr ((toUR P b hs hs').output x y) S = expect (uniform (Equiv.Perm (Fin n))) fun π =>
      Pr (P.output (layerOf π (embed n a b x) (hs x)) (layerOf π (embed n a (!b) y) (hs' y)))
        {j | decode (π.symm j) ∈ S} := by
  simp only [OneWay.output, toUR, Pr_bind, expect_bind, expect_map, Pr_map]
  rfl

/-- "Hide the planted discrepancy." If the layer protocol finds a discrepancy with probability at
least `c`, the protocol for the universal relation finds one with probability at least `c/2`. -/
theorem toUR_success {c : ℝ}
    (hP : ∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) (hn : 2 * h + 1 + a ≤ n)
    {x y : Word h} (hxy : x ≠ y) : c / 2 ≤ Pr ((toUR P b hs hs').output x y) {i | x i ≠ y i} := by
  classical
  set U := fun π : Equiv.Perm (Fin n) => layerOf π (embed n a b x) (hs x) with hU
  set V := fun π : Equiv.Perm (Fin n) => layerOf π (embed n a (!b) y) (hs' y) with hV
  let p₀ : Fin n := ⟨2 * h, by omega⟩
  obtain ⟨k₀, hk₀, hxk, hyk⟩ := exists_typed hxy hn b (a := a)
  have hp₀k₀ : p₀ ≠ k₀ := fun h' => hk₀ (by rw [← h'])
  have hxp : embed n a b x p₀ = b := embedNat_planted
  have hyp : embed n a (!b) y p₀ = !b := embedNat_planted
  -- The probability that the address read back is `k`.
  let q : Equiv.Perm (Fin n) → Fin n → ℝ := fun π k =>
    Pr (P.output (U π) (V π)) {j | π.symm j = k}
  let D : Equiv.Perm (Fin n) → ℝ := fun π =>
    Pr (P.output (U π) (V π)) {j | (U π).val j ≠ (V π).val j}
  have hD (π : Equiv.Perm (Fin n)) : c ≤ D π := hP _ _
  have hmem (π : Equiv.Perm (Fin n)) (j : Fin n) :
      (U π).val j ≠ (V π).val j ↔ embed n a b x (π.symm j) ≠ embed n a (!b) y (π.symm j) := Iff.rfl
  -- Step 1: the success probability, discrepancy by discrepancy.
  have hstep (π : Equiv.Perm (Fin n)) : D π - q π p₀ ≤
      Pr (P.output (U π) (V π)) {j | x (decode (π.symm j)) ≠ y (decode (π.symm j))} := by
    have hsub : {j | (U π).val j ≠ (V π).val j} ⊆
        {j | x (decode (π.symm j)) ≠ y (decode (π.symm j))} ∪ {j | π.symm j = p₀} := by
      intro j hj
      by_cases hjp : π.symm j = p₀
      · exact Or.inr hjp
      · refine Or.inl (ne_of_embed_ne (a := a) (b := b) (b' := !b) (fun h' => hjp (Fin.ext h')) ?_)
        exact (hmem π j).mp hj
    have := (Pr_mono (P.output (U π) (V π)) hsub).trans (Pr_union_le (P.output (U π) (V π)) _ _)
    simp only [D, q]
    linarith
  -- Step 2: the planted and the other typed discrepancy are both discrepancies.
  have hpair (π : Equiv.Perm (Fin n)) : q π p₀ + q π k₀ ≤ D π := by
    simp only [q, D, Pr_eq_expect]
    rw [← expect_add]
    refine expect_mono _ fun j => ?_
    by_cases h₁ : π.symm j = p₀
    · have h₂ : π.symm j ≠ k₀ := h₁ ▸ hp₀k₀
      have h₃ : (U π).val j ≠ (V π).val j := by
        rw [hmem, h₁, hxp, hyp]
        cases b <;> simp
      simp [h₁, h₃, hp₀k₀]
    · by_cases h₂ : π.symm j = k₀
      · have h₃ : (U π).val j ≠ (V π).val j := by
          rw [hmem, h₂, hxk, hyk]
          cases b <;> simp
        simp [h₂, h₃, hp₀k₀.symm]
      · simp only [Set.mem_ofPred_eq, h₁, h₂, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
  -- Step 3: "by invariance under permuting positions of that type".
  let σ := Equiv.swap p₀ k₀
  have hUσ (π : Equiv.Perm (Fin n)) : U (π * σ) = U π := Subtype.ext (by
    change permute (π * σ) (embed n a b x) = permute π (embed n a b x)
    rw [permute_mul, permute_swap (hxp.trans hxk.symm)])
  have hVσ (π : Equiv.Perm (Fin n)) : V (π * σ) = V π := Subtype.ext (by
    change permute (π * σ) (embed n a (!b) y) = permute π (embed n a (!b) y)
    rw [permute_mul, permute_swap (hyp.trans hyk.symm)])
  have hqσ (π : Equiv.Perm (Fin n)) : q (π * σ) p₀ = q π k₀ := by
    simp only [q, hUσ, hVσ]
    refine congrArg _ (Set.ext fun j => ?_)
    simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_def, Equiv.symm_trans_apply, σ,
      Equiv.symm_swap]
    constructor
    · intro h'
      have := congrArg (Equiv.swap p₀ k₀) h'
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    · intro h'
      rw [h', Equiv.swap_apply_right]
  have hsym : expect (uniform (Equiv.Perm (Fin n))) (fun π => q π k₀) =
      expect (uniform (Equiv.Perm (Fin n))) fun π => q π p₀ := by
    rw [← expect_uniform_equiv (Equiv.mulRight σ) fun π => q π p₀]
    simp only [Equiv.coe_mulRight, hqσ]
  -- Step 4: combine.
  rw [Pr_toUR_output]
  have hE₁ := expect_mono (uniform (Equiv.Perm (Fin n))) hstep
  have hE₂ := expect_mono (uniform (Equiv.Perm (Fin n))) hpair
  have hE₃ := le_expect (uniform (Equiv.Perm (Fin n))) hD
  rw [expect_sub] at hE₁
  rw [expect_add, hsym] at hE₂
  change _ ≤ expect _ fun π =>
    Pr (P.output (U π) (V π)) {j | x (decode (π.symm j)) ≠ y (decode (π.symm j))}
  linarith

end Reduction

/-! ### Lemma 8.5 -/

/-- **Lemma 8.5** (Finding a difference between adjacent layers). "Let `t=t(n)` be an integer with
`min(t,n-t)=Θ(n)`. One party holds a word of weight `t` on `n` bits and the other a word of weight
`t-1`. In either direction, a public-coin one-way protocol that lets the receiver find a differing
coordinate with fixed positive success probability on every such pair uses `Ω(log^2 n)` bits."

`min(t,n-t)=Θ(n)` is `θ n ≤ t` and `θ n ≤ n - t` for a fixed `θ > 0`. The constants depend on `θ`
and the success probability `c`. -/
theorem layer_lower_bound (hUR : UniversalRelationBound) {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t ≤ n → θ * n ≤ t → θ * n ≤ (n - t : ℕ) →
      (∀ P : OneWay (Layer n t) (Layer n (t - 1)) n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) → K * logb 2 n ^ 2 ≤ P.bits) ∧
      (∀ P : OneWay (Layer n (t - 1)) (Layer n t) n,
        (∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) → K * logb 2 n ^ 2 ≤ P.bits) := by
  obtain ⟨c', hc', h₀, H⟩ := ur_lower_bound hUR (half_pos hc)
  -- `h = min(t-1, n-t) ≥ θ n / 2` once `n ≥ 2/θ`, and then `log h ≥ (log n)/2` for large `n`.
  obtain ⟨A, hA⟩ : ∃ A : ℕ, 2 / θ + 2 * h₀ / θ + 2 / θ ≤ A := ⟨⌈2 / θ + 2 * h₀ / θ + 2 / θ⌉₊,
    Nat.le_ceil _⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, -2 * logb 2 (θ / 2) ≤ B := ⟨⌈-2 * logb 2 (θ / 2)⌉₊, Nat.le_ceil _⟩
  refine ⟨c' / 4, by positivity, A + 2 ^ B, fun n t hn htn ht hnt => ?_⟩
  have hnA : (A : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_right A _).trans hn
  have hlogn : (B : ℝ) ≤ logb 2 n := le_logb_of_two_pow_le ((Nat.le_add_left _ _).trans hn)
  set h := min (t - 1) (n - t) with hh
  have hθn : 2 / θ ≤ n := by
    have : 0 ≤ 2 * (h₀ : ℝ) / θ := by positivity
    linarith
  have hθn' : 2 ≤ θ * n := by
    rw [div_le_iff₀ hθ] at hθn
    linarith
  have hhθ : θ * n / 2 ≤ h := by
    have h₁ : θ * n - 1 ≤ (t - 1 : ℕ) := by
      have : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by linarith)
      push_cast [this]
      linarith
    have h₂ : θ * n - 1 ≤ h := by
      rcases min_choice (t - 1) (n - t) with h' | h' <;> rw [hh, h'] <;> linarith
    linarith
  have hh₀ : h₀ ≤ h := by
    have : (h₀ : ℝ) ≤ h := by
      have h₁ : 2 * h₀ / θ ≤ n := by
        have : 0 ≤ 2 / θ := by positivity
        linarith
      rw [div_le_iff₀ hθ] at h₁
      linarith
    exact_mod_cast this
  have hh₁ : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := by linarith
    exact_mod_cast this
  have : NeZero h := ⟨by omega⟩
  -- `log² h ≥ log² n / 4`.
  have hlog : logb 2 n ^ 2 / 4 ≤ logb 2 h ^ 2 := by
    have hpos : (0 : ℝ) < θ * n / 2 := by linarith
    have h₁ : logb 2 (θ * n / 2) ≤ logb 2 h := Real.logb_le_logb_of_le one_lt_two hpos hhθ
    have h₂ : logb 2 (θ * n / 2) = logb 2 (θ / 2) + logb 2 n := by
      rw [show θ * n / 2 = θ / 2 * n by ring, Real.logb_mul (by positivity) (by
        have h2θ : (0 : ℝ) < 2 / θ := by positivity
        have : (0 : ℝ) < n := by linarith
        exact this.ne')]
    have h₃ : logb 2 n / 2 ≤ logb 2 h := by linarith
    have h₄ : 0 ≤ logb 2 n / 2 := by
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      linarith
    nlinarith
  have hsize : 2 * h + 1 + (t - 1 - h) ≤ n := by omega
  have hcore {s s' : ℕ} (b : Bool) (P : OneWay (Layer n s) (Layer n s') n)
      (hs : ∀ x : Word h, weight (embed n (t - 1 - h) b x) = s)
      (hs' : ∀ y : Word h, weight (embed n (t - 1 - h) (!b) y) = s')
      (hP : ∀ u v, c ≤ Pr (P.output u v) {j | u.val j ≠ v.val j}) :
      c' / 4 * logb 2 n ^ 2 ≤ P.bits := by
    have h₁ := H h hh₀ (toUR P b hs hs') fun x y hxy => toUR_success P b hs hs' hP hsize hxy
    rw [bits_toUR] at h₁
    nlinarith
  refine ⟨fun P hP => hcore true P (fun x => ?_) (fun y => ?_) hP,
    fun P hP => hcore false P (fun x => ?_) (fun y => ?_) hP⟩ <;>
  · rw [weight_embed hsize]
    simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false]
    omega

end TrulyConcurrentDebate
