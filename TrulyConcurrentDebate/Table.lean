module

public import TrulyConcurrentDebate.SimpleSketch
public import TrulyConcurrentDebate.RowCode
public import TrulyConcurrentDebate.CircuitSize

/-!
# Two formats for a table of replies

Construction 5.1 and Lemma 5.2. A raw row consists of the label, the shift and the raw fields that
the data copies supply for one question. Its encoding is `RowCode.enc`.

The two formats differ in the rows and the fields. Both the lemma and its circuit hold for any
fields of small depth from which every bit of the word can be read, so the general statements are
about `raw : Word m → T → Word N → Word n`, giving the `n` raw fields at a shift, a row and a word.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Relative distance -/

section Distance

variable {ι : Type*} [Fintype ι]

/-- The relative Hamming distance of two words indexed by `ι`. -/
noncomputable def relDist {A : Type*} [DecidableEq A] (W W' : ι → A) : ℝ :=
  (Finset.univ.filter fun i => W i ≠ W' i).card / Fintype.card ι

variable {A : Type*} [DecidableEq A]

theorem relDist_nonneg (W W' : ι → A) : 0 ≤ relDist W W' := by
  rw [relDist]; positivity

theorem relDist_le_one (W W' : ι → A) : relDist W W' ≤ 1 := by
  rw [relDist]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)

theorem relDist_comm (W W' : ι → A) : relDist W W' = relDist W' W := by
  simp only [relDist, ne_comm]

@[simp] theorem relDist_self (W : ι → A) : relDist W W = 0 := by
  simp [relDist]

/-- The distance does not depend on how the positions are numbered. -/
theorem relDist_comp {κ : Type*} [Fintype κ] (e : κ ≃ ι) (W W' : ι → A) :
    relDist (W ∘ e) (W' ∘ e) = relDist W W' := by
  rw [relDist, relDist, Fintype.card_congr e]
  refine congrArg (fun c : ℕ => (c : ℝ) / _) (Finset.card_equiv e fun i => ?_)
  simp

end Distance

/-! ### Construction 5.1 -/

section Table

variable {N m n : ℕ} {T : Type}

/-- A raw row, the raw fields prefixed "by the claimed label and an `m`-bit shift `σ`". -/
def rowBits (b : Bool) (σ : Word m) (u : Word n) : Word (1 + m + n) :=
  Fin.append (Fin.append (fun _ : Fin 1 => b) σ) u

@[simp] theorem rowBits_label (b : Bool) (σ : Word m) (u : Word n) (i : Fin 1) :
    rowBits b σ u (Fin.castAdd n (Fin.castAdd m i)) = b := by
  simp only [rowBits, Fin.append_left]

@[simp] theorem rowBits_shift (b : Bool) (σ : Word m) (u : Word n) (i : Fin m) :
    rowBits b σ u (Fin.castAdd n (Fin.natAdd 1 i)) = σ i := by
  simp only [rowBits, Fin.append_left, Fin.append_right]

@[simp] theorem rowBits_field (b : Bool) (σ : Word m) (u : Word n) (i : Fin n) :
    rowBits b σ u (Fin.natAdd (1 + m) i) = u i := by
  simp only [rowBits, Fin.append_right]

theorem rowBits_inj {b b' : Bool} {σ σ' : Word m} {u u' : Word n} :
    rowBits b σ u = rowBits b' σ' u' ↔ b = b' ∧ σ = σ' ∧ u = u' := by
  refine ⟨fun h => ⟨?_, funext fun i => ?_, funext fun i => ?_⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  · simpa using congrFun h (Fin.castAdd n (Fin.castAdd m 0))
  · simpa using congrFun h (Fin.castAdd n (Fin.natAdd 1 i))
  · simpa using congrFun h (Fin.natAdd (1 + m) i)

/-- **Equation (5.1)**. The table whose row at `t` encodes the label `b`, the shift `σ` and the
fields `R t`. "The label and shift are sent once per table and reused in every row." -/
def table (E : RowCode (1 + m + n)) (b : Bool) (σ : Word m) (R : T → Word n) :
    T × Place (1 + m + n) → Bool := fun w => E.enc (rowBits b σ (R w.1)) w.2

/-- **Construction 5.1**. "A valid table is one in which a single pair `(x, σ)` gives every row."
Its label is `f(x)`. -/
def ValidTable (E : RowCode (1 + m + n)) (raw : Word m → T → Word N → Word n) (f : Word N → Bool)
    (W : T × Place (1 + m + n) → Bool) : Prop :=
  ∃ x σ, W = table E (f x) σ fun t => raw σ t x

/-- The seed `s ⊕ σ`. -/
def shiftSeed (s σ : Word m) : Word m := fun i => xor (s i) (σ i)

theorem shiftSeed_comm (s σ : Word m) : shiftSeed s σ = shiftSeed σ s :=
  funext fun _ => Bool.xor_comm _ _

@[simp] theorem shiftSeed_shiftSeed (s σ : Word m) : shiftSeed (shiftSeed s σ) σ = s :=
  funext fun i => by simp [shiftSeed]

/-- Adding a fixed shift permutes the seeds. -/
def shiftEquiv (σ : Word m) : Word m ≃ Word m where
  toFun s := shiftSeed s σ
  invFun s := shiftSeed s σ
  left_inv s := shiftSeed_shiftSeed s σ
  right_inv s := shiftSeed_shiftSeed s σ

/-- `H_v(x, w) = ⨁_{a : w_a = 1} H_{v,a}(x)`, "where the empty sum is the zero block". Here the
blocks are those of any list. -/
def maskedSum {ℓ f : ℕ} (H : Fin ℓ → Word f) (w : Word ℓ) : Word f :=
  fun i => (Finset.univ.filter fun a => w a = true).fold xor false fun a => H a i

/-- The vector `e_a` with a single one. -/
def unitMask {ℓ : ℕ} (a : Fin ℓ) : Word ℓ := fun b => decide (b = a)

/-- **Equation (7.2)**, `L_w(h) ⊕ L_{w ⊕ e_a}(h) = h_a`. -/
theorem maskedSum_xor {ℓ f : ℕ} (H : Fin ℓ → Word f) (w : Word ℓ) (a : Fin ℓ) :
    shiftSeed (maskedSum H w) (maskedSum H (shiftSeed w (unitMask a))) = H a := by
  classical
  funext i
  refine toF₂_injective ?_
  rw [shiftSeed, toF₂_xor, maskedSum, maskedSum, toF₂_fold_xor, toF₂_fold_xor, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_eq_single a]
  · simp only [shiftSeed, unitMask, decide_true]
    cases w a <;> simp
  · intro b _ hb
    simp only [shiftSeed, unitMask, hb, decide_false, Bool.xor_false]
    cases w b
    · simp
    · simp only [ite_true]
      exact CharTwo.add_self_eq_zero _
  · exact fun h => absurd (Finset.mem_univ a) h

section Formats

variable {ℓ c f : ℕ}

/-- The fields of the first format as a word, `C_v(x)` and all fine blocks. -/
def allFields (C : Word c) (H : Fin ℓ → Word f) : Word (c + ℓ * f) :=
  Fin.append C fun w => H (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2

theorem allFields_block (C : Word c) (H : Fin ℓ → Word f) (a : Fin ℓ) (i : Fin f) :
    allFields C H (Fin.natAdd c (finProdFinEquiv (a, i))) = H a i := by
  rw [allFields, Fin.append_right, Equiv.symm_apply_apply]

/-- The fields of the second format as a word, a coarse string and two blocks. -/
def twoFields (C : Word c) (H H' : Word f) : Word (c + f + f) := Fin.append (Fin.append C H) H'

theorem allFields_inj {C C' : Word c} {H H' : Fin ℓ → Word f} :
    allFields C H = allFields C' H' ↔ C = C' ∧ H = H' := by
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun a => funext fun i => ?_⟩, by
    rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa [allFields] using congrFun h (Fin.castAdd (ℓ * f) i)
  · have := congrFun h (Fin.natAdd c (finProdFinEquiv (a, i)))
    rwa [allFields_block, allFields_block] at this

theorem twoFields_inj {C C' : Word c} {H₀ H₀' H₁ H₁' : Word f} :
    twoFields C H₀ H₁ = twoFields C' H₀' H₁' ↔ C = C' ∧ H₀ = H₀' ∧ H₁ = H₁' := by
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩, by
    rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  · simpa [twoFields] using congrFun h (Fin.castAdd f (Fin.castAdd f i))
  · simpa [twoFields] using congrFun h (Fin.castAdd f (Fin.natAdd c i))
  · simpa [twoFields] using congrFun h (Fin.natAdd (c + f) i)

/-- The raw fields of `W^all`, with rows indexed by the question `s`. "For a question `s ∈ {0,1}^m`
use seed `v = s ⊕ σ`." -/
def allRaw (S : Sketch N ℓ (Word m) (Word c) (Word f)) (σ s : Word m) (x : Word N) :
    Word (c + ℓ * f) :=
  allFields (S.coarse (shiftSeed s σ) x) fun a => S.fine (shiftSeed s σ) a x

/-- The raw fields of `W^mask`, with rows indexed by `(s, w)`. -/
def maskRaw (S : Sketch N ℓ (Word m) (Word c) (Word f)) (σ : Word m) (t : Word m × Word ℓ)
    (x : Word N) : Word (c + f + f) :=
  twoFields (S.coarse (shiftSeed t.1 σ) x)
    (maskedSum (fun a => S.fine (shiftSeed t.1 σ) a x) t.2)
    (maskedSum (fun a => S.fine (shiftSeed t.1 σ) a x) t.2)

end Formats

/-! ### Lemma 5.2, one account of most replies -/

/-- **Lemma 5.2**, second part. "Encode arbitrary raw reply fields at each row with the same
announced `b, σ` throughout. If the resulting table is within relative Hamming distance `δ < 1/4` of
a valid table, then some fixed `x` with `f(x) = b` gives *all* the raw fields at shift `σ` outside a
fraction `4δ` of the rows." -/
theorem exists_account [Fintype T] [Nonempty T] (E : RowCode (1 + m + n))
    (raw : Word m → T → Word N → Word n) (f : Word N → Bool) {b : Bool} {σ : Word m}
    {R : T → Word n} {W : T × Place (1 + m + n) → Bool} (hW : ValidTable E raw f W) {δ : ℝ}
    (hδ : δ < 1 / 4) (hdist : relDist (table E b σ R) W ≤ δ) :
    ∃ x, f x = b ∧ ((Finset.univ.filter fun t => R t ≠ raw σ t x).card : ℝ) ≤
      4 * δ * Fintype.card T := by
  classical
  obtain ⟨x, σ', rfl⟩ := hW
  have hk : 1 ≤ 1 + m + n := by omega
  have hplace : 0 < Fintype.card (Place (1 + m + n)) := by
    rw [card_place]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  -- "Different raw rows change at least a quarter of their encoded bits."
  have hcount : (Finset.univ.filter fun t => rowBits b σ (R t) ≠
      rowBits (f x) σ' (raw σ' t x)).card * Fintype.card (Place (1 + m + n)) ≤
        4 * (Finset.univ.filter fun w => table E b σ R w ≠
          table E (f x) σ' (fun t => raw σ' t x) w).card := by
    have hsum : (Finset.univ.filter fun w => table E b σ R w ≠
        table E (f x) σ' (fun t => raw σ' t x) w).card =
          ∑ t, (Finset.univ.filter fun h => E.enc (rowBits b σ (R t)) h ≠
            E.enc (rowBits (f x) σ' (raw σ' t x)) h).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
      rfl
    rw [hsum, Finset.mul_sum, ← smul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun t ht => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    exact E.distance _ _ (Finset.mem_filter.mp ht).2
  have hbad : ((Finset.univ.filter fun t => rowBits b σ (R t) ≠
      rowBits (f x) σ' (raw σ' t x)).card : ℝ) ≤ 4 * δ * Fintype.card T := by
    rw [relDist, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)] at hdist
    have h : ((Finset.univ.filter fun t => rowBits b σ (R t) ≠
        rowBits (f x) σ' (raw σ' t x)).card : ℝ) * Fintype.card (Place (1 + m + n)) ≤
          4 * (Finset.univ.filter fun w => table E b σ R w ≠
            table E (f x) σ' (fun t => raw σ' t x) w).card := by exact_mod_cast hcount
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hplace : (0 : ℝ) < _)
    linarith
  -- "Changing the label or shift would affect every row, impossible at distance `δ < 1/4`."
  have hex : ∃ t, rowBits b σ (R t) = rowBits (f x) σ' (raw σ' t x) := by
    by_contra h
    push Not at h
    rw [Finset.filter_true_of_mem fun t _ => h t, Finset.card_univ] at hbad
    nlinarith
  obtain ⟨t, ht⟩ := hex
  obtain ⟨rfl, rfl, -⟩ := rowBits_inj.mp ht
  refine ⟨x, rfl, hbad.trans' (Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_))⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, rowBits_inj] at ht ⊢
  exact ht

/-! ### The circuit that recognises valid tables -/

/-- A function of small depth applied to functions of small depth. -/
theorem HasDepth.subst {d d' k : ℕ} {g : Word k → Bool} (hg : HasDepth d g)
    {x : Word N → Word k} (hx : ∀ j, HasDepth d' fun z => x z j) :
    HasDepth (d' + d) fun z => g (x z) := by
  obtain ⟨φ, hφ, h⟩ := hg
  refine HasDepth.congr (g := fun z => φ.eval (x z)) ?_ fun z => h (x z)
  clear h
  induction φ generalizing d with
  | lit j b =>
    cases b
    · exact ((hx j).not.mono (Nat.le_add_right _ _)).congr fun z => by
        simp only [Formula.eval]; cases x z j <;> rfl
    · exact ((hx j).mono (Nat.le_add_right _ _)).congr fun z => by
        simp only [Formula.eval]; cases x z j <;> rfl
  | const b => exact .const b
  | and φ ψ h₁ h₂ =>
    rw [Formula.depth] at hφ
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hφ)
    exact (h₁ (by omega : φ.depth ≤ e)).and (h₂ (by omega : ψ.depth ≤ e))
  | or φ ψ h₁ h₂ =>
    rw [Formula.depth] at hφ
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hφ)
    exact (h₁ (by omega : φ.depth ≤ e)).or (h₂ (by omega : ψ.depth ≤ e))

/-- A balanced AND. -/
theorem hasDepth_forall {ι : Type*} {d k : ℕ} [Fintype ι] (g : ι → Word N → Bool)
    (hg : ∀ j, HasDepth d (g j)) (hk : Fintype.card ι ≤ 2 ^ k) :
    HasDepth (d + k) fun z => decide (∀ j, g j z = true) := by
  refine (hasDepth_exists (fun j z => !g j z) (fun j => (hg j).not) k Finset.univ hk).not.congr
    fun z => ?_
  rw [← decide_not]
  exact decide_eq_decide.mpr (by simp)

/-- "Selection by an address." A function chosen by `m` bits that are themselves computed. -/
theorem hasDepth_select {d : ℕ} (σ : Word N → Word m) (hσ : ∀ i, HasDepth d fun z => σ z i)
    (g : Word m → Word N → Bool) (hg : ∀ s, HasDepth d (g s)) :
    HasDepth (d + 2 * m + 1) fun z => g (σ z) z := by
  have h (s : Word m) : HasDepth (d + m + 1) fun z =>
      decide (σ z = s) && g s z := by
    refine ((hasDepth_forall (k := m) (fun i z => σ z i == s i) (fun i => ?_) ?_).congr
      fun z => decide_eq_decide.mpr (by simp only [beq_iff_eq, funext_iff])).and
        ((hg s).mono (Nat.le_add_right _ _))
    · cases hs : s i
      · exact (hσ i).not.congr fun z => by cases σ z i <;> rfl
      · exact (hσ i).congr fun z => by cases σ z i <;> rfl
    · rw [Fintype.card_fin]
      exact Nat.lt_two_pow_self.le
  refine ((hasDepth_exists _ h m Finset.univ (by simp)).mono (by omega)).congr fun z => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨s, -, hs⟩
    rw [Bool.and_eq_true, decide_eq_true_iff] at hs
    obtain rfl := hs.1
    exact hs.2
  · refine fun hs => ⟨σ z, Finset.mem_univ _, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨rfl, hs⟩

/-- The raw fields have depth at most `d`, and each bit of the word can be read from some row, at
every shift. -/
structure SimpleFields (raw : Word m → T → Word N → Word n) (d : ℕ) : Prop where
  depth : ∀ σ t i, HasDepth d fun x => raw σ t x i
  reads : ∀ σ j, ∃ t i, ∀ x, raw σ t x i = x j

section Recognise

variable (E : RowCode (1 + m + n)) (raw : Word m → T → Word N → Word n)

/-- A bit of a raw row, decoded from its encoding. -/
def decodeRow (W : T × Place (1 + m + n) → Bool) (t : T) (i : Fin (1 + m + n)) : Bool :=
  decide (∑ h, E.decoder i h * toF₂ (W (t, h)) = 1)

theorem decodeRow_table (b : Bool) (σ : Word m) (R : T → Word n) (t : T) :
    decodeRow E (table E b σ R) t = rowBits b σ (R t) :=
  funext fun i => toF₂_injective ((toF₂_decide _).trans (E.dec_eq (rowBits b σ (R t)) i).symm)

/-- The label and the shift decoded "from the first row", and the candidate word. Its bits are read
at the rows `row` and fields `pos`. -/
structure Decoder (t₀ : T) where
  row : Word m → Fin N → T
  pos : Word m → Fin N → Fin n
  reads : ∀ σ j x, raw σ (row σ j) x (pos σ j) = x j

variable {raw}

theorem SimpleFields.nonempty_decoder {d : ℕ} (h : SimpleFields raw d) (t₀ : T) :
    Nonempty (Decoder raw t₀) := by
  choose row pos hr using h.reads
  exact ⟨⟨row, pos, hr⟩⟩

namespace Decoder

variable {E} {t₀ : T} (D : Decoder raw t₀)

variable (E) in
/-- The decoded label. -/
def label (_ : Decoder raw t₀) (W : T × Place (1 + m + n) → Bool) : Bool :=
  decodeRow E W t₀ (Fin.castAdd n (Fin.castAdd m 0))

variable (E) in
/-- The decoded shift. -/
def shift (_ : Decoder raw t₀) (W : T × Place (1 + m + n) → Bool) : Word m :=
  fun i => decodeRow E W t₀ (Fin.castAdd n (Fin.natAdd 1 i))

variable (E) in
/-- The decoded word. -/
def word (W : T × Place (1 + m + n) → Bool) : Word N := fun j =>
  decodeRow E W (D.row (D.shift E W) j) (Fin.natAdd (1 + m) (D.pos (D.shift E W) j))

variable (E) in
/-- "Recompute all rows, and reject on any discrepancy." -/
def Agrees (W : T × Place (1 + m + n) → Bool) : Prop :=
  W = table E (D.label E W) (D.shift E W) fun t => raw (D.shift E W) t (D.word E W)

theorem validTable_iff (f : Word N → Bool) (W : T × Place (1 + m + n) → Bool) :
    ValidTable E raw f W ↔ D.Agrees E W ∧ f (D.word E W) = D.label E W := by
  constructor
  · rintro ⟨x, σ, rfl⟩
    have hb : D.label E (table E (f x) σ fun t => raw σ t x) = f x := by
      rw [label, decodeRow_table, rowBits_label]
    have hσ : D.shift E (table E (f x) σ fun t => raw σ t x) = σ := by
      funext i
      rw [shift, decodeRow_table, rowBits_shift]
    have hx : D.word E (table E (f x) σ fun t => raw σ t x) = x := by
      funext j
      rw [word, decodeRow_table, rowBits_field, hσ, D.reads]
    rw [Agrees, hb, hσ, hx]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, hf⟩
    refine ⟨D.word E W, D.shift E W, ?_⟩
    rw [hf]
    exact h

section Depth

variable {L Λ τ d : ℕ} (e : T × Place (1 + m + n) ≃ Fin L)

theorem hasDepth_decodeRow (hΛ : Fintype.card (Place (1 + m + n)) ≤ 2 ^ Λ) (t : T)
    (i : Fin (1 + m + n)) : HasDepth (2 * Λ) fun z : Word L => decodeRow E (z ∘ e) t i := by
  refine (hasDepth_linear (d := 0) (fun h (z : Word L) => z (e (t, h))) (fun h =>
    (HasDepth.lit (e (t, h)) false).congr fun z => Bool.xor_false _) hΛ (E.decoder i)).mono ?_
  omega

theorem hasDepth_word (hΛ : Fintype.card (Place (1 + m + n)) ≤ 2 ^ Λ) (j : Fin N) :
    HasDepth (2 * Λ + 2 * m + 1) fun z : Word L => D.word E (z ∘ e) j :=
  hasDepth_select (fun z => D.shift E (z ∘ e)) (fun _ => hasDepth_decodeRow e hΛ _ _)
    (fun s z => decodeRow E (z ∘ e) (D.row s j) (Fin.natAdd (1 + m) (D.pos s j)))
      fun _ => hasDepth_decodeRow e hΛ _ _

open scoped Classical in
theorem hasDepth_agrees [Fintype T] (hraw : ∀ σ t i, HasDepth d fun x => raw σ t x i)
    (hΛ : Fintype.card (Place (1 + m + n)) ≤ 2 ^ Λ) (hk : 1 + m + n ≤ 2 ^ Λ)
    (hτ : Fintype.card T ≤ 2 ^ τ) :
    HasDepth (5 * Λ + 4 * m + d + τ + 4) fun z : Word L => decide (D.Agrees E (z ∘ e)) := by
  let row (t : T) (z : Word L) : Word (1 + m + n) := rowBits (D.label E (z ∘ e))
    (D.shift E (z ∘ e)) (raw (D.shift E (z ∘ e)) t (D.word E (z ∘ e)))
  have hrow (t : T) (i : Fin (1 + m + n)) :
      HasDepth (2 * Λ + 4 * m + d + 2) fun z => row t z i := by
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        exact ((hasDepth_decodeRow e hΛ _ _).mono (by omega)).congr fun z =>
          (rowBits_label (D.label E (z ∘ e)) _ _ i).symm
      | right i =>
        exact ((hasDepth_decodeRow e hΛ _ _).mono (by omega)).congr fun z =>
          (rowBits_shift _ (D.shift E (z ∘ e)) _ i).symm
    | right i =>
      refine HasDepth.congr ?_ fun z => (rowBits_field _ _ _ i).symm
      refine (hasDepth_select (d := 2 * Λ + 2 * m + 1 + d) (fun z => D.shift E (z ∘ e))
        (fun i => (hasDepth_decodeRow e hΛ _ _).mono (by omega))
        (fun s z => raw s t (D.word E (z ∘ e)) i) fun s => ?_).mono (by omega)
      exact (hraw s t i).subst fun j => D.hasDepth_word e hΛ j
  have hplace (w : T × Place (1 + m + n)) : HasDepth (4 * Λ + 4 * m + d + 4) fun z : Word L =>
      !xor (z (e w)) (E.enc (row w.1 z) w.2) := by
    refine HasDepth.not (HasDepth.mono (d := 4 * Λ + 4 * m + d + 2 + 2) (HasDepth.xor ?_ ?_) le_rfl)
    · exact (HasDepth.lit (e w) false).congr fun z => Bool.xor_false _
    · refine ((hasDepth_linear (fun i z => row w.1 z i) (hrow w.1) (by rwa [Fintype.card_fin])
        (E.coeff w.2)).mono (by omega)).congr fun z => toF₂_injective ?_
      rw [toF₂_decide, E.enc_eq]
  have hcard : Fintype.card (T × Place (1 + m + n)) ≤ 2 ^ (τ + Λ) := by
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hτ hΛ
  refine ((hasDepth_forall _ hplace hcard).mono (by omega)).congr fun z => decide_eq_decide.mpr ?_
  simp only [Bool.not_eq_true', Agrees, funext_iff]
  refine forall_congr' fun w => ?_
  change _ ↔ z (e w) = E.enc (row w.1 z) w.2
  cases z (e w) <;> cases E.enc (row w.1 z) w.2 <;> simp

include D in
open scoped Classical in
/-- "We need just one copy of the circuit for `f`", here together with its dual because negations
are only allowed at the inputs. -/
theorem exists_circuit [Fintype T] (hraw : ∀ σ t i, HasDepth d fun x => raw σ t x i)
    (hΛ : Fintype.card (Place (1 + m + n)) ≤ 2 ^ Λ) (hk : 1 + m + n ≤ 2 ^ Λ)
    (hτ : Fintype.card T ≤ 2 ^ τ) (C : Circuit N) : ∃ K : Circuit L,
      K.size ≤ (2 * N + 3) * 2 ^ (5 * Λ + 4 * m + d + τ + 5) + 2 * C.size + 5 ∧
        ∀ z, K.eval z = decide (ValidTable E raw C.eval (z ∘ e)) := by
  have hagrees := D.hasDepth_agrees (E := E) e hraw hΛ hk hτ
  rw [show 5 * Λ + 4 * m + d + τ + 5 = 5 * Λ + 4 * m + d + τ + 4 + 1 from rfl]
  have hword (j : Fin N) : HasDepth (5 * Λ + 4 * m + d + τ + 4) fun z : Word L =>
    D.word E (z ∘ e) j := (D.hasDepth_word e hΛ j).mono (by omega)
  have hlabel : HasDepth (5 * Λ + 4 * m + d + τ + 4) fun z : Word L => D.label E (z ∘ e) :=
    (hasDepth_decodeRow e hΛ _ _).mono (by omega)
  generalize 5 * Λ + 4 * m + d + τ + 4 = Δ at *
  obtain ⟨L₁, hL₁, -, hl₁, hm₁⟩ := Program.nil.exists_family N _ hword
  obtain ⟨L₂, hL₂, -, hl₂, hC, hC'⟩ := hL₁.exists_comp C (fun z => D.word E (z ∘ e)) hm₁
  obtain ⟨L₃, hL₃, hs₃, hl₃, hb⟩ := hL₂.exists_depth hlabel
  obtain ⟨L₄, hL₄, hs₄, hl₄, hb'⟩ := hL₃.exists_depth hlabel.not
  obtain ⟨L₅, hL₅, hs₅, hl₅, hagree⟩ := hL₄.exists_depth hagrees
  have h₁ := hL₅.and (hs₅ (hs₄ hb)) (hs₅ (hs₄ (hs₃ hC)))
  have h₂ := h₁.and (List.mem_cons_of_mem _ (hs₅ hb'))
    (List.mem_cons_of_mem _ (hs₅ (hs₄ (hs₃ hC'))))
  have h₃ := h₂.or (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h₄ := h₃.and (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    hagree))) List.mem_cons_self
  obtain ⟨K, hK, heval⟩ := h₄.exists_circuit
  refine ⟨K, ?_, fun z => ?_⟩
  · rw [hK]
    simp only [List.length_cons, List.length_nil] at hl₁ ⊢
    rw [show (2 * N + 3) * 2 ^ (Δ + 1) = N * (2 * 2 ^ (Δ + 1)) + 3 * 2 ^ (Δ + 1) by ring]
    omega
  · rw [heval, Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, D.validTable_iff, Bool.and_eq_true, Bool.or_eq_true]
    refine and_congr Iff.rfl ?_
    cases D.label E (z ∘ e) <;> cases C.eval (D.word E (z ∘ e)) <;> simp

end Depth

end Decoder

end Recognise

/-! ### Both formats have small depth -/

section Simple

variable {ℓ c f : ℕ} {S : Sketch N ℓ (Word m) (Word c) (Word f)} {d : ℕ}

theorem Sketch.Simple.allRaw (hS : S.Simple d) : SimpleFields (allRaw S) d where
  depth σ s i := by
    induction i using Fin.addCases with
    | left i =>
      refine (hS.coarse (shiftSeed s σ) i).congr fun x => ?_
      rw [TrulyConcurrentDebate.allRaw, allFields, Fin.append_left]
    | right i =>
      refine (hS.fine (shiftSeed s σ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).congr
        fun x => ?_
      rw [TrulyConcurrentDebate.allRaw, allFields, Fin.append_right]
  reads σ j := by
    obtain ⟨v, i, h⟩ := hS.reads j
    refine ⟨shiftSeed v σ, Fin.castAdd _ i, fun x => ?_⟩
    rw [TrulyConcurrentDebate.allRaw, allFields, Fin.append_left, shiftSeed_shiftSeed, h]

theorem Sketch.Simple.maskedSum (hS : S.Simple d) (v : Word m) (w : Word ℓ) (i : Fin f) :
    HasDepth (d + 2 * ℓ) fun x =>
      TrulyConcurrentDebate.maskedSum (fun a => S.fine v a x) w i := by
  refine hasDepth_fold_xor (fun a x => S.fine v a x i) (fun a => hS.fine v a i) ℓ _ ?_
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_fin]
  exact Nat.lt_two_pow_self.le

theorem Sketch.Simple.maskRaw (hS : S.Simple d) : SimpleFields (maskRaw S) (d + 2 * ℓ) where
  depth σ t i := by
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        refine ((hS.coarse (shiftSeed t.1 σ) i).mono (Nat.le_add_right _ _)).congr fun x => ?_
        rw [TrulyConcurrentDebate.maskRaw, twoFields, Fin.append_left, Fin.append_left]
      | right i =>
        refine (hS.maskedSum (shiftSeed t.1 σ) t.2 i).congr fun x => ?_
        rw [TrulyConcurrentDebate.maskRaw, twoFields, Fin.append_left, Fin.append_right]
    | right i =>
      refine (hS.maskedSum (shiftSeed t.1 σ) t.2 i).congr fun x => ?_
      rw [TrulyConcurrentDebate.maskRaw, twoFields, Fin.append_right]
  reads σ j := by
    obtain ⟨v, i, h⟩ := hS.reads j
    refine ⟨(shiftSeed v σ, fun _ => false), Fin.castAdd _ (Fin.castAdd _ i), fun x => ?_⟩
    rw [TrulyConcurrentDebate.maskRaw, twoFields, Fin.append_left, Fin.append_left,
      shiftSeed_shiftSeed, h]

end Simple

/-! ### The size of the circuit -/

theorem two_pow_clog_le {N : ℕ} (hN : 1 ≤ N) : 2 ^ Nat.clog 2 (2 * N) ≤ (N + 1) ^ 2 := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := 2 * N) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  have h₂ : 2 ^ Nat.clog 2 (2 * N) = 2 * 2 ^ (Nat.clog 2 (2 * N)).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one]
    exact congrArg (2 ^ ·) (Nat.sub_add_cancel hpos).symm
  nlinarith [sq_nonneg ((N : ℤ) - 1)]

theorem card_place_le_pow {A ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ A * ℓ) (hn : n ≤ A * ℓ ^ 2) :
    Fintype.card (Place (1 + m + n)) ≤ 2 ^ ((9 + 4 * A) * ℓ) ∧
      1 + m + n ≤ 2 ^ ((9 + 4 * A) * ℓ) := by
  have hk : 1 + m + n ≤ 2 ^ (1 + 2 * A + 2 * ℓ) := by
    have h₁ : 1 + m + n ≤ (1 + 2 * A) * ℓ ^ 2 := by nlinarith
    have h₂ : 1 + 2 * A ≤ 2 ^ (1 + 2 * A) := Nat.lt_two_pow_self.le
    have h₃ : ℓ ^ 2 ≤ 2 ^ (2 * ℓ) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
    rw [pow_add]
    exact h₁.trans (Nat.mul_le_mul h₂ h₃)
  constructor
  · refine (card_place_le (by omega)).trans ((Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_left hk 2)).trans ?_)
    rw [← pow_mul, show 8 = 2 ^ 3 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact hk.trans (Nat.pow_le_pow_right two_pos (by nlinarith))

open scoped Classical in
/-- **Lemma 5.2**, first part. "For either format there is a circuit of size `poly_η(N) + O(S)`
recognising valid tables." The constant `A` bounds the parameters of the sketch, so it depends on
`η` alone. The positions of the table are numbered by `e`, and their number is polynomial as well.
-/
theorem exists_recogniser (A : ℕ) : ∃ c : ℕ, ∀ {N m n d τ : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (E : RowCode (1 + m + n)) {raw : Word m → T → Word N → Word n} (_ : SimpleFields raw d),
      1 ≤ N → m ≤ A * Nat.clog 2 (2 * N) → n ≤ A * Nat.clog 2 (2 * N) ^ 2 →
        d ≤ A * Nat.clog 2 (2 * N) → τ ≤ A * Nat.clog 2 (2 * N) → Fintype.card T ≤ 2 ^ τ →
          Fintype.card (T × Place (1 + m + n)) ≤ (N + 1) ^ c ∧
            ∀ {L : ℕ} (e : T × Place (1 + m + n) ≃ Fin L) (C : Circuit N), ∃ K : Circuit L,
              K.size ≤ (N + 1) ^ c + 2 * C.size ∧
                ∀ z, K.eval z = decide (ValidTable E raw C.eval (z ∘ e)) := by
  refine ⟨2 * (56 + 26 * A), ?_⟩
  intro N m n d τ T _ _ E raw hraw hN hm hn hd hτ hT
  have hpow := two_pow_clog_le hN
  have h2N : 2 * N ≤ 2 ^ Nat.clog 2 (2 * N) := Nat.le_pow_clog one_lt_two _
  have hℓ : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos one_lt_two (by omega)
  generalize Nat.clog 2 (2 * N) = ℓ at *
  obtain ⟨hΛ, hk⟩ := card_place_le_pow hℓ hm hn
  have hN' (k : ℕ) (hk : k ≤ (56 + 26 * A) * ℓ) : 2 ^ k ≤ (N + 1) ^ (2 * (56 + 26 * A)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left hpow _)
    rw [← pow_mul, mul_comm ℓ]
    exact Nat.pow_le_pow_right two_pos hk
  constructor
  · rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hT hΛ).trans ?_
    rw [← pow_add]
    exact hN' _ (by nlinarith)
  · intro L e C
    obtain ⟨D⟩ := hraw.nonempty_decoder (Classical.arbitrary T)
    obtain ⟨K, hK, heval⟩ := D.exists_circuit (E := E) e hraw.depth hΛ hk hT C
    refine ⟨K, hK.trans ?_, heval⟩
    have h₁ : 5 * ((9 + 4 * A) * ℓ) + 4 * m + d + τ + 5 ≤ (50 + 26 * A) * ℓ := by nlinarith
    have h₂ : 2 * N + 3 ≤ 2 ^ (3 * ℓ) := by
      have : 2 ^ ℓ * 2 ^ 2 ≤ 2 ^ (3 * ℓ) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right two_pos (by omega)
      omega
    have h₃ : (2 * N + 3) * 2 ^ (5 * ((9 + 4 * A) * ℓ) + 4 * m + d + τ + 5) ≤
        2 ^ ((53 + 26 * A) * ℓ) := by
      refine (Nat.mul_le_mul h₂ (Nat.pow_le_pow_right two_pos h₁)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
    have h₄ : 2 ^ ((53 + 26 * A) * ℓ) * 2 ^ 3 ≤ (N + 1) ^ (2 * (56 + 26 * A)) := by
      rw [← pow_add]
      exact hN' _ (by nlinarith)
    have h₅ : 1 ≤ 2 ^ ((53 + 26 * A) * ℓ) := Nat.one_le_two_pow
    omega

end Table

end TrulyConcurrentDebate
