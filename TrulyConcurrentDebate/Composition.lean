module

public import TrulyConcurrentDebate.ConstraintGraph
public import TrulyConcurrentDebate.LongCode

/-!
# Composition with the long-code tester

Dinur, *The PCP theorem by gap amplification*, Lemma 3.5 (Composition): a constraint graph over a
large alphabet becomes one over a constant alphabet, losing a constant factor of the violations.
Her proof has two steps. "(Robustization:) Let e : Σ → {0, 1}^ℓ be any error-correcting-code with
linear rate and relative distance ρ > 0". "(Composition:) Run an assignment tester P on each c̃."
The decoding of an assignment is as in her proof: "letting for each v ∈ V σ(v) to be a value whose
encoding via e is closest to σ′([v])".

Here the code of a value at a vertex `v` is its Hadamard code (relative distance `1/2`) followed by
`2^b` copies of a label bit `lab v a`, so that the code has distance at least `1/4`. The label
bits are the formalisation's device for proximity: the copies of the input move to them. The
assignment tester is the long-code tester of `LongCode`. Its tests read up to six bits, so each
test becomes a vertex holding six answers, joined by six edges to the bits it reads. An edge accepts
when the answers pass the test and agree with the bit at its other end. This step, which makes the
tester's constraints binary as Dinur's Definition 3.1 asks, costs a factor `6`.

The step theorem `compose_step` gives the soundness constant `1/15360 = 1/(6 · 16 · 160)` and moves
the copies by at most `3840 N |E| / (D m |R|)` times the new violations, when every vertex of a copy
is the first end of at least `D` edges and holds at most `N` copies.
-/

@[expose] public section

namespace TrulyConcurrentDebate.PCPP

open Finset LongCode Linearity

/-! ### Distances of joined words -/

section Join

variable {α : Type*} [DecidableEq α]

theorem card_filter_append {a b : ℕ} (x x' : Fin a → α) (y y' : Fin b → α) :
    #{i | Fin.append x y i ≠ Fin.append x' y' i} = #{i | x i ≠ x' i} + #{i | y i ≠ y' i} := by
  simp only [card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The distance of two joined words of equal halves is the mean of the distances of the halves. -/
theorem relDist_append {n : ℕ} (x x' y y' : Fin n → α) :
    relDist (Fin.append x y) (Fin.append x' y') = (relDist x x' + relDist y y') / 2 := by
  unfold relDist
  rw [card_filter_append]
  simp only [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    field_simp
    ring

theorem relDist_triangle {ι : Type*} [Fintype ι] (x y z : ι → α) :
    relDist x z ≤ relDist x y + relDist y z := by
  classical
  unfold relDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (univ.filter fun i => x i ≠ z i) ⊆
      (univ.filter fun i => x i ≠ y i) ∪ (univ.filter fun i => y i ≠ z i) := by
    intro i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro h
    by_contra h'
    push Not at h'
    exact h (h'.1.trans h'.2)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

end Join

/-! ### The Hadamard code -/

/-- The words of `b` elements of `GF(2)`, numbered by `finFunctionFinEquiv`. -/
def wordEquiv (b : ℕ) : Fin (2 ^ b) ≃ (Fin b → ZMod 2) := finFunctionFinEquiv.symm

/-- The Hadamard code of a word `c` of `b` elements of `GF(2)`: its inner products with all such
words. -/
def had {b : ℕ} (c : Fin b → ZMod 2) (i : Fin (2 ^ b)) : Bool :=
  decide (dot c (wordEquiv b i) ≠ 0)

/-- Two different words have Hadamard codes at relative distance `1/2`. -/
theorem relDist_had {b : ℕ} {c c' : Fin b → ZMod 2} (h : c ≠ c') :
    relDist (had c) (had c') = 1 / 2 := by
  have e : relDist (had c) (had c') = relDist (fun f : Fin b → ZMod 2 => decide (dot c f ≠ 0))
      (fun f => decide (dot c' f ≠ 0)) :=
    relDist_comp (wordEquiv b) (fun f => decide (dot c f ≠ 0)) (fun f => decide (dot c' f ≠ 0))
  rw [e]
  unfold relDist
  have hc := card_dot_ne h
  have hset : (univ.filter fun f : Fin b → ZMod 2 => decide (dot c f ≠ 0) ≠ decide (dot c' f ≠ 0)) =
      univ.filter fun f => dot c f ≠ dot c' f := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    rcases zmod_two_cases (dot c f) with h1 | h1 <;>
      rcases zmod_two_cases (dot c' f) with h2 | h2 <;> simp [h1, h2]
  rw [hset]
  have hpos : (0 : ℝ) < Fintype.card (Fin b → ZMod 2) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hpos.ne']
  linarith

/-! ### Blocks -/

/-- The length of a block: `2^b` bits of a Hadamard code and `2^b` copies of a label bit. -/
abbrev blen (b : ℕ) : ℕ := 2 ^ b + 2 ^ b

/-- The number of bits the tester reads at an edge: the blocks of its two ends. -/
abbrev tlen (b : ℕ) : ℕ := blen b + blen b

theorem tlen_pos (b : ℕ) : 0 < tlen b := by
  have := Nat.two_pow_pos b
  unfold tlen blen
  omega

section Blocks

variable {A : Type*} {b : ℕ}

/-- The block of a value `a`: the Hadamard code of `code a`, then `2^b` copies of `l a`. -/
def blk (code : A → Fin b → ZMod 2) (l : A → Bool) (a : A) : Fin (blen b) → Bool :=
  Fin.append (had (code a)) fun _ => l a

/-- **The distance of the code of blocks** is at least `1/4`. -/
theorem quarter_le_relDist_blk {code : A → Fin b → ZMod 2} (hcode : Function.Injective code)
    (l : A → Bool) {a a' : A} (h : a ≠ a') : 1 / 4 ≤ relDist (blk code l a) (blk code l a') := by
  rw [blk, blk, relDist_append, relDist_had (hcode.ne h)]
  linarith [relDist_nonneg (fun _ : Fin (2 ^ b) => l a) (fun _ => l a')]

/-- The predicate of an edge with constraint `c` on the joined blocks of its ends: they are the
blocks of two values that satisfy `c`. This is Dinur's `c̃`. -/
def pred [Fintype A] (code : A → Fin b → ZMod 2) (l l' : A → Bool) (c : A → A → Bool)
    (z : Pt (tlen b)) : Bool :=
  decide (∃ a a', c a a' = true ∧ z = Fin.append (blk code l a) (blk code l' a'))

end Blocks

/-! ### The tester with six answers -/

section Tester

variable {s : ℕ}

/-- The coins of the tester, shared by its five tests: a position and five functions. -/
abbrev Coins (s : ℕ) := Fin s × Fn s × Fn s × Fn s × Fn s × Fn s

/-- A test: which of the five tests, and its coins. -/
abbrev Test (s : ℕ) := Fin 5 × Coins s

/-- A query of the tester: a bit of its input or an entry of its table. -/
abbrev Query (s : ℕ) := Fin s ⊕ Fn s

/-- The six queries of a test (a test with fewer queries repeats one). -/
def queries (ψ : Pt s → Bool) (τ : Test s) : Fin 6 → Query s :=
  ![![.inr τ.2.2.1, .inr τ.2.2.2.1, .inr (τ.2.2.1 + τ.2.2.2.1), .inr τ.2.2.1, .inr τ.2.2.1,
      .inr τ.2.2.1],
    ![.inr (τ.2.2.1 * τ.2.2.2.1 + τ.2.2.2.2.1), .inr τ.2.2.2.2.1,
      .inr (τ.2.2.1 + τ.2.2.2.2.2.1), .inr τ.2.2.2.2.2.1, .inr (τ.2.2.2.1 + τ.2.2.2.2.2.2),
      .inr τ.2.2.2.2.2.2],
    ![.inr (1 + τ.2.2.1), .inr τ.2.2.1, .inr τ.2.2.1, .inr τ.2.2.1, .inr τ.2.2.1, .inr τ.2.2.1],
    ![.inr (τ.2.2.1 + τ.2.2.2.1), .inr τ.2.2.2.1,
      .inr (τ.2.2.1 * LongCode.indicator ψ + τ.2.2.2.2.1),
      .inr τ.2.2.2.2.1, .inr τ.2.2.1, .inr τ.2.2.1],
    ![.inl τ.2.1, .inr (LongCode.coord τ.2.1 + τ.2.2.1), .inr τ.2.2.1, .inr τ.2.2.1, .inr τ.2.2.1,
      .inr τ.2.2.1]] τ.1

/-- Whether six answers pass a test. -/
def accept (t : Fin 5) (α : Fin 6 → Bool) : Bool :=
  ![decide (LongCode.bit (α 0) + LongCode.bit (α 1) = LongCode.bit (α 2)),
    decide (LongCode.bit (α 0) + LongCode.bit (α 1) =
      (LongCode.bit (α 2) + LongCode.bit (α 3)) * (LongCode.bit (α 4) + LongCode.bit (α 5))),
    decide (LongCode.bit (α 0) + LongCode.bit (α 1) = 1),
    decide (LongCode.bit (α 0) + LongCode.bit (α 1) = LongCode.bit (α 2) + LongCode.bit (α 3)),
    decide (LongCode.bit (α 0) = LongCode.bit (α 1) + LongCode.bit (α 2))] t

/-- The answers of an input `z` and a table `T` of bits. -/
def view (z : Pt s) (T : Fn s → Bool) : Query s → Bool := Sum.elim z T

/-- A test of the six answers of an input and a table is the corresponding test of `LongCode`. -/
theorem accept_view (ψ : Pt s → Bool) (z : Pt s) (T : Fn s → Bool) (τ : Test s) :
    accept τ.1 (view z T ∘ queries ψ τ) =
      ![test₁ (fun f => LongCode.bit (T f)) (τ.2.2.1, τ.2.2.2.1),
        test₂ (fun f => LongCode.bit (T f)) τ.2.2,
        test₃ (fun f => LongCode.bit (T f)) τ.2.2.1,
        test₄ ψ (fun f => LongCode.bit (T f)) (τ.2.2.1, τ.2.2.2.1, τ.2.2.2.2.1),
        test₅ z (fun f => LongCode.bit (T f)) (τ.2.1, τ.2.2.1)] τ.1 := by
  obtain ⟨t, k, f₁, f₂, f₃, f₄, f₅⟩ := τ
  fin_cases t <;> rfl

theorem bit_decide_eq_one (x : ZMod 2) : LongCode.bit (decide (x = 1)) = x := by
  rcases zmod_two_cases x with rfl | rfl <;> rfl

/-- **Completeness of the tester with six answers**: the long code of a satisfying input passes. -/
theorem accept_code {ψ : Pt s → Bool} {z : Pt s} (hz : ψ z = true) (τ : Test s) :
    accept τ.1 (view z (fun f => decide (f z = 1)) ∘ queries ψ τ) = true := by
  rw [accept_view]
  have hA : (fun f : Fn s => LongCode.bit (decide (f z = 1))) = code z := by
    funext f
    exact bit_decide_eq_one (f z)
  rw [hA]
  obtain ⟨t, k, f₁, f₂, f₃, f₄, f₅⟩ := τ
  fin_cases t
  · exact test₁_code z _
  · exact test₂_code z _
  · exact test₃_code z _
  · exact test₄_code hz _
  · exact test₅_code z _

/-- **The rejection probability of the tester with six answers** is that of `LongCode`. -/
theorem prob_reject (hs : 0 < s) (ψ : Pt s → Bool) (z : Pt s) (T : Fn s → Bool) :
    prob (fun τ : Test s => !accept τ.1 (view z T ∘ queries ψ τ)) =
      reject ψ z (fun f => LongCode.bit (T f)) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  simp only [accept_view]
  rw [prob_prod, Fin.sum_univ_five]
  unfold reject
  set A : Fn s → ZMod 2 := fun f => LongCode.bit (T f)
  have h₁ : prob (fun w : Coins s => !test₁ A (w.2.1, w.2.2.1)) = prob fun q => !test₁ A q := by
    rw [prob_eq_snd (q := fun x : Fn s × Fn s × Fn s × Fn s × Fn s => !test₁ A (x.1, x.2.1))
      fun _ _ => rfl]
    exact prob_fst_snd_fst (fun q => !test₁ A q)
  have h₂ : prob (fun w : Coins s => !test₂ A w.2) = prob fun q => !test₂ A q :=
    prob_snd (fun q => !test₂ A q)
  have h₃ : prob (fun w : Coins s => !test₃ A w.2.1) = prob fun h => !test₃ A h := by
    rw [prob_eq_snd (q := fun x : Fn s × Fn s × Fn s × Fn s × Fn s => !test₃ A x.1)
      fun _ _ => rfl]
    exact prob_fst (fun h => !test₃ A h)
  have h₄ : prob (fun w : Coins s => !test₄ ψ A (w.2.1, w.2.2.1, w.2.2.2.1)) =
      prob fun q => !test₄ ψ A q := by
    rw [prob_eq_snd (q := fun x : Fn s × Fn s × Fn s × Fn s × Fn s =>
      !test₄ ψ A (x.1, x.2.1, x.2.2.1)) fun _ _ => rfl]
    rw [prob_prod, prob_prod (fun q => !test₄ ψ A q)]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    exact prob_fst_snd_fst (fun q => !test₄ ψ A (x, q))
  have h₅ : prob (fun w : Coins s => !test₅ z A (w.1, w.2.1)) = prob fun q => !test₅ z A q :=
    prob_fst_snd_fst (fun q => !test₅ z A q)
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₅]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rfl

end Tester

/-- A fraction is at most `c` times a fraction over a product if every point that it counts has a
fibre with fraction at least `1/c`. -/
theorem prob_le_mul_prob {α β : Type*} [Fintype α] [Fintype β] (p : α → Bool) (q : α × β → Bool)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, p x = true → 1 ≤ c * prob fun y => q (x, y)) :
    prob p ≤ c * prob q := by
  have hp : prob p = (∑ x, if p x = true then (1 : ℝ) else 0) / Fintype.card α := by
    unfold prob
    rw [natCast_card_filter]
  rw [hp, prob_prod q, mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  split_ifs with hx
  · exact h x hx
  · exact mul_nonneg hc (prob_nonneg _)

/-! ### The composed graph -/

namespace CGraph

variable {V E A R : Type*} {m b : ℕ} (P : CGraph V E A R m) [Fintype A]
  (code : A → Fin b → ZMod 2) (lab : V → A → Bool)

/-- The vertices of the composed graph: the bits of the blocks, the entries of the tables of the
edges, and the tests of the edges. -/
abbrev CVert (V E : Type*) (b : ℕ) := (V × Fin (blen b)) ⊕ (E × Fn (tlen b)) ⊕ (E × Test (tlen b))

/-- The predicate of an edge, Dinur's `c̃`. -/
def edgePred (e : E) : Pt (tlen b) → Bool :=
  pred code (lab (P.src e)) (lab (P.tgt e)) (P.con e)

/-- The vertex holding a query of the tester at the edge `e`. -/
def qvert (e : E) : Query (tlen b) → CVert V E b
  | .inl k => .inl (Fin.addCases (motive := fun _ => V × Fin (blen b)) (fun k => (P.src e, k))
      (fun k => (P.tgt e, k)) k)
  | .inr f => .inr (.inl (e, f))

/-- **The composed graph** `G ∘ P` (Dinur, Lemma 3.5). The new alphabet is six bits. An edge joins
a test to the vertex of one of its queries, and accepts when the six answers at the test pass it and
the answer to that query is the first bit at the other end. The copies of the input move to the
label bits of the blocks of their vertices. -/
def compose : CGraph (CVert V E b) ((E × Test (tlen b)) × Fin 6) (Fin 6 → Bool)
    (R × Fin (2 ^ b)) m where
  src d := .inr (.inr d.1)
  tgt d := P.qvert d.1.1 (queries (P.edgePred code lab d.1.1) d.1.2 d.2)
  con d α γ := accept d.1.2.1 α && (α d.2 == γ 0)
  slot j := .inl (P.slot (j.1, j.2.1), Fin.natAdd (2 ^ b) j.2.2)
  ext _ γ := γ 0

variable {P code lab}

/-- The bits of the block at a vertex. -/
def bits (σ' : CVert V E b → Fin 6 → Bool) (v : V) : Fin (blen b) → Bool :=
  fun k => σ' (.inl (v, k)) 0

/-- The table at an edge. -/
def tab (σ' : CVert V E b → Fin 6 → Bool) (e : E) : Fn (tlen b) → Bool :=
  fun f => σ' (.inr (.inl (e, f))) 0

/-- The input of the tester at an edge: the joined blocks of its ends. -/
def input (P : CGraph V E A R m) (σ' : CVert V E b → Fin 6 → Bool) (e : E) : Pt (tlen b) :=
  Fin.append (bits σ' (P.src e)) (bits σ' (P.tgt e))

omit [Fintype A] in
theorem view_eq (σ' : CVert V E b → Fin 6 → Bool) (e : E) (q : Query (tlen b)) :
    view (input P σ' e) (tab σ' e) q = σ' (P.qvert e q) 0 := by
  rcases q with k | f
  · induction k using Fin.addCases with
    | left k =>
      simp only [view, input, qvert, Sum.elim_inl, Fin.append_left, Fin.addCases_left, bits]
    | right k =>
      simp only [view, input, qvert, Sum.elim_inl, Fin.append_right, Fin.addCases_right, bits]
  · rfl

/-- If a test fails, one of its six edges is violated, whatever the answers at the test. -/
theorem exists_not_holds (σ' : CVert V E b → Fin 6 → Bool) (e : E) (τ : Test (tlen b))
    (h : accept τ.1 (view (input P σ' e) (tab σ' e) ∘ queries (P.edgePred code lab e) τ) = false) :
    ∃ i, (P.compose code lab).holds σ' ((e, τ), i) = false := by
  set α := σ' (.inr (.inr (e, τ)))
  by_cases hα : accept τ.1 α = true
  · have hne : α ≠ view (input P σ' e) (tab σ' e) ∘ queries (P.edgePred code lab e) τ := by
      intro heq
      rw [heq, h] at hα
      exact Bool.false_ne_true hα
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, ?_⟩
    simp only [holds, compose, Bool.and_eq_false_iff]
    right
    rw [beq_eq_false_iff_ne, ← view_eq (P := P) σ' e]
    exact hi
  · refine ⟨0, ?_⟩
    simp only [holds, compose, Bool.and_eq_false_iff]
    left
    simpa using hα

variable [Fintype E]

/-- **The new violations bound the failed tests**: the fraction of failed tests, over the edges
and the tests, is at most six times the fraction of violated edges of the composed graph. -/
theorem prob_fail_le (σ' : CVert V E b → Fin 6 → Bool) :
    prob (fun d : E × Test (tlen b) =>
        !accept d.2.1 (view (input P σ' d.1) (tab σ' d.1) ∘ queries (P.edgePred code lab d.1) d.2))
      ≤ 6 * (P.compose code lab).unsat σ' := by
  refine prob_le_mul_prob _ (fun d : (E × Test (tlen b)) × Fin 6 =>
    !(P.compose code lab).holds σ' d) (by norm_num) fun d hd => ?_
  obtain ⟨i, hi⟩ := exists_not_holds σ' d.1 d.2 (by simpa using hd)
  have h1 : (1 : ℝ) ≤ #{i' : Fin 6 | (!(P.compose code lab).holds σ' (d, i')) = true} := by
    exact_mod_cast card_pos.mpr ⟨i, by simp [hi]⟩
  unfold prob
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

/-- The rejection probability of the tester at an edge. -/
noncomputable def rej (P : CGraph V E A R m) (code : A → Fin b → ZMod 2) (lab : V → A → Bool)
    (σ' : CVert V E b → Fin 6 → Bool) (e : E) : ℝ :=
  prob fun τ : Test (tlen b) =>
    !accept τ.1 (view (input P σ' e) (tab σ' e) ∘ queries (P.edgePred code lab e) τ)

omit [Fintype E] in
theorem rej_eq (σ' : CVert V E b → Fin 6 → Bool) (e : E) :
    rej P code lab σ' e =
      reject (P.edgePred code lab e) (input P σ' e) (fun f => LongCode.bit (tab σ' e f)) :=
  prob_reject (tlen_pos b) _ _ _

omit [Fintype E] in
theorem rej_nonneg (σ' : CVert V E b → Fin 6 → Bool) (e : E) : 0 ≤ rej P code lab σ' e :=
  prob_nonneg _

/-- The rejection probabilities add up to at most `6 |E|` times the new violations. -/
theorem sum_rej_le (σ' : CVert V E b → Fin 6 → Bool) :
    ∑ e, rej P code lab σ' e ≤ 6 * Fintype.card E * (P.compose code lab).unsat σ' := by
  have h := prob_fail_le (P := P) (code := code) (lab := lab) σ'
  have h2 : prob (fun d : E × Test (tlen b) =>
        !accept d.2.1 (view (input P σ' d.1) (tab σ' d.1) ∘ queries (P.edgePred code lab d.1) d.2))
      = (∑ e, rej P code lab σ' e) / Fintype.card E := prob_prod _
  rw [h2] at h
  rcases Nat.eq_zero_or_pos (Fintype.card E) with hE | hE
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    simp
  · have hE' : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
    rw [div_le_iff₀ hE'] at h
    linarith

/-! ### Decoding -/

variable [Nonempty A]

omit [Fintype E] in
variable (code lab) in
/-- The decoding (Dinur's proof of Lemma 3.5): at each vertex, a value whose block is closest to
the bits there. -/
noncomputable def decode (σ' : CVert V E b → Fin 6 → Bool) (v : V) : A :=
  (univ.exists_min_image (fun a => relDist (bits σ' v) (blk code (lab v) a)) univ_nonempty).choose

omit [Fintype E] in
theorem decode_le (σ' : CVert V E b → Fin 6 → Bool) (v : V) (a : A) :
    relDist (bits σ' v) (blk code (lab v) (decode code lab σ' v)) ≤
      relDist (bits σ' v) (blk code (lab v) a) :=
  (univ.exists_min_image (fun a => relDist (bits σ' v) (blk code (lab v) a))
    univ_nonempty).choose_spec.2 a (mem_univ a)

/-- The distance of the bits at a vertex from the block of their decoding. -/
noncomputable def far (code : A → Fin b → ZMod 2) (lab : V → A → Bool)
    (σ' : CVert V E b → Fin 6 → Bool) (v : V) : ℝ :=
  relDist (bits σ' v) (blk code (lab v) (decode code lab σ' v))

omit [Fintype E] in
theorem far_nonneg (σ' : CVert V E b → Fin 6 → Bool) (v : V) : 0 ≤ far code lab σ' v :=
  relDist_nonneg _ _

omit [Fintype E] in
/-- Every input that the predicate of an edge accepts is at least half as far from the input of
the tester as the bits at its first end are from their decoding. -/
theorem half_far_le (σ' : CVert V E b → Fin 6 → Bool) (e : E) (z : Pt (tlen b))
    (hz : P.edgePred code lab e z = true) :
    far code lab σ' (P.src e) / 2 ≤ relDist (input P σ' e) z := by
  simp only [edgePred, pred, decide_eq_true_eq] at hz
  obtain ⟨a, a', -, rfl⟩ := hz
  rw [input, relDist_append]
  have := decode_le (code := code) (lab := lab) σ' (P.src e) a
  have := relDist_nonneg (bits σ' (P.tgt e)) (blk code (lab (P.tgt e)) a')
  unfold far
  linarith

omit [Fintype E] in
/-- At an edge that the decoding violates, every input that the predicate accepts is at distance
at least `1/16` from the input of the tester. -/
theorem sixteenth_le_relDist (hcode : Function.Injective code) (σ' : CVert V E b → Fin 6 → Bool)
    (e : E) (he : P.holds (decode code lab σ') e = false) (z : Pt (tlen b))
    (hz : P.edgePred code lab e z = true) : 1 / 16 ≤ relDist (input P σ' e) z := by
  simp only [edgePred, pred, decide_eq_true_eq] at hz
  obtain ⟨a, a', hc, rfl⟩ := hz
  rw [input, relDist_append]
  have key (v : V) (a : A) (ha : a ≠ decode code lab σ' v) :
      1 / 8 ≤ relDist (bits σ' v) (blk code (lab v) a) := by
    have h1 := quarter_le_relDist_blk hcode (lab v) ha
    have h2 := relDist_triangle (blk code (lab v) a) (bits σ' v)
      (blk code (lab v) (decode code lab σ' v))
    have h3 := decode_le (code := code) (lab := lab) σ' v a
    rw [relDist_comm (blk code (lab v) a) (bits σ' v)] at h2
    linarith
  have hn1 := relDist_nonneg (bits σ' (P.src e)) (blk code (lab (P.src e)) a)
  have hn2 := relDist_nonneg (bits σ' (P.tgt e)) (blk code (lab (P.tgt e)) a')
  by_cases h1 : a = decode code lab σ' (P.src e)
  · by_cases h2 : a' = decode code lab σ' (P.tgt e)
    · rw [h1, h2] at hc
      simp only [holds] at he
      rw [he] at hc
      exact absurd hc Bool.false_ne_true
    · linarith [key _ _ h2]
  · linarith [key _ _ h1]

omit [Fintype E] in
/-- **Soundness at an edge**: the tester rejects an edge that the decoding violates with
probability at least `1/2560 = (1/16)/160`. -/
theorem rej_ge_of_not_holds (hcode : Function.Injective code) (σ' : CVert V E b → Fin 6 → Bool)
    (e : E) (he : P.holds (decode code lab σ') e = false) : 1 / 2560 ≤ rej P code lab σ' e := by
  rw [rej_eq]
  have := reject_ge (tlen_pos b) (P.edgePred code lab e) (input P σ' e)
    (fun f => LongCode.bit (tab σ' e f)) (μ := 1 / 16) (by norm_num)
    (sixteenth_le_relDist hcode σ' e he)
  linarith

omit [Fintype E] in
/-- **Proximity at an edge**: the tester rejects an edge with probability at least `1/320` of the
distance of the bits at its first end from their decoding. -/
theorem far_le_rej (σ' : CVert V E b → Fin 6 → Bool) (e : E) :
    far code lab σ' (P.src e) / 320 ≤ rej P code lab σ' e := by
  rw [rej_eq]
  have hf : far code lab σ' (P.src e) / 2 ≤ 1 := by
    have h0 : far code lab σ' (P.src e) ≤ 1 := relDist_le_one _ _
    linarith
  have := reject_ge (tlen_pos b) (P.edgePred code lab e) (input P σ' e)
    (fun f => LongCode.bit (tab σ' e f)) hf (half_far_le σ' e)
  linarith

/-! ### Soundness -/

/-- The decoding violates at most `15360` times the new violations. -/
theorem unsat_decode_le (hcode : Function.Injective code)
    (σ' : CVert V E b → Fin 6 → Bool) :
    P.unsat (decode code lab σ') ≤ 15360 * (P.compose code lab).unsat σ' := by
  rcases Nat.eq_zero_or_pos (Fintype.card E) with hE | hE
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    have : P.unsat (decode code lab σ') = 0 := by
      unfold unsat prob
      simp
    rw [this]
    exact mul_nonneg (by norm_num) (unsat_nonneg _ _)
  have hE' : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have hsum : (#{e | (!P.holds (decode code lab σ') e) = true} : ℝ) / 2560 ≤
      ∑ e, rej P code lab σ' e := by
    rw [natCast_card_filter, sum_div]
    refine sum_le_sum fun e _ => ?_
    split_ifs with he
    · simpa using rej_ge_of_not_holds hcode σ' e (by simpa using he)
    · simpa using rej_nonneg σ' e
  have h := sum_rej_le (P := P) (code := code) (lab := lab) σ'
  unfold unsat prob
  rw [div_le_iff₀ hE']
  change _ ≤ 15360 * (P.compose code lab).unsat σ' * _
  linarith

omit [Fintype E] in
/-- The copies of the input at the label bits of a block are at most twice the distance of the
bits from their decoding away from the label of the decoding. -/
theorem prob_label_ne_le (σ' : CVert V E b → Fin 6 → Bool) (v : V) (x : Bool) :
    prob (fun k : Fin (2 ^ b) => σ' (.inl (v, Fin.natAdd (2 ^ b) k)) 0 != x) ≤
      (if lab v (decode code lab σ' v) != x then 1 else 0) + 2 * far code lab σ' v := by
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  set a := decode code lab σ' v
  have h₁ := prob_or_le (fun k : Fin (2 ^ b) => decide (bits σ' v (Fin.natAdd (2 ^ b) k) ≠ lab v a))
    (fun _ => lab v a != x)
  have h₂ : prob (fun k : Fin (2 ^ b) => σ' (.inl (v, Fin.natAdd (2 ^ b) k)) 0 != x) ≤
      prob (fun k : Fin (2 ^ b) => decide (bits σ' v (Fin.natAdd (2 ^ b) k) ≠ lab v a) ||
        (lab v a != x)) := by
    refine prob_mono fun k hk => ?_
    by_cases h : σ' (.inl (v, Fin.natAdd (2 ^ b) k)) 0 = lab v a
    · simp only [bits, h] at hk ⊢
      simp [hk]
    · simp only [bits, Bool.or_eq_true]
      exact Or.inl (decide_eq_true h)
  rw [prob_const] at h₁
  have h₃ : prob (fun k : Fin (2 ^ b) => decide (bits σ' v (Fin.natAdd (2 ^ b) k) ≠ lab v a)) ≤
      2 * far code lab σ' v := by
    rw [prob_ne_eq_relDist]
    unfold far
    conv_rhs => rw [← Fin.append_castAdd_natAdd (f := bits σ' v)]
    rw [blk, relDist_append]
    linarith [relDist_nonneg (fun i => bits σ' v (Fin.castAdd (2 ^ b) i)) (had (code a))]
  linarith

variable [DecidableEq V]

/-- The distances of the vertices of the copies from their decodings add up to at most
`320 N / D` times the rejection probabilities. -/
theorem sum_far_le (σ' : CVert V E b → Fin 6 → Bool) [Fintype R] {D N : ℕ}
    (hD : ∀ j, D ≤ #{e | P.src e = P.slot j}) (hN : ∀ v, #{j | P.slot j = v} ≤ N) :
    D * ∑ j, far code lab σ' (P.slot j) ≤ 320 * N * ∑ e, rej P code lab σ' e := by
  have h₁ (j : Fin m × R) : D * far code lab σ' (P.slot j) ≤
      320 * ∑ e, if P.src e = P.slot j then rej P code lab σ' e else 0 := by
    rw [← sum_filter, mul_sum]
    calc (D : ℝ) * far code lab σ' (P.slot j)
        ≤ #{e | P.src e = P.slot j} * far code lab σ' (P.slot j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hD j) (far_nonneg σ' _)
      _ = ∑ e ∈ univ.filter (fun e => P.src e = P.slot j), far code lab σ' (P.slot j) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ univ.filter (fun e => P.src e = P.slot j), 320 * rej P code lab σ' e := by
          refine sum_le_sum fun e he => ?_
          rw [mem_filter] at he
          have := far_le_rej (P := P) (code := code) (lab := lab) σ' e
          rw [he.2] at this
          linarith
  have h₂ : ∑ j : Fin m × R, ∑ e, (if P.src e = P.slot j then rej P code lab σ' e else 0) ≤
      N * ∑ e, rej P code lab σ' e := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rej_nonneg σ' e)
    have : #(univ.filter fun j : Fin m × R => P.src e = P.slot j) ≤ N := by
      have := hN (P.src e)
      simpa [eq_comm] using this
    exact_mod_cast this
  rw [mul_sum]
  calc ∑ j, (D : ℝ) * far code lab σ' (P.slot j)
      ≤ ∑ j : Fin m × R, 320 * ∑ e, (if P.src e = P.slot j then rej P code lab σ' e else 0) :=
        sum_le_sum fun j _ => h₁ j
    _ = 320 * ∑ j : Fin m × R, ∑ e, (if P.src e = P.slot j then rej P code lab σ' e else 0) := by
        rw [mul_sum]
    _ ≤ 320 * (N * ∑ e, rej P code lab σ' e) :=
        mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ = 320 * N * ∑ e, rej P code lab σ' e := by ring

/-- **Proximity of the composed graph**: the copies move by at most `3840 N |E| / (D m |R|)` times
the new violations. -/
theorem dist_compose_le [Fintype R] (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) {D N : ℕ}
    (hD0 : 0 < D) (hD : ∀ j, D ≤ #{e | P.src e = P.slot j}) (hN : ∀ v, #{j | P.slot j = v} ≤ N)
    (σ' : CVert V E b → Fin 6 → Bool) (w : Fin m → Bool) :
    (P.compose code lab).dist σ' w ≤ P.dist (decode code lab σ') w +
      3840 * N * Fintype.card E / (D * (m * Fintype.card R)) * (P.compose code lab).unsat σ' := by
  have hu := (P.compose code lab).unsat_nonneg σ'
  have hd := P.dist_nonneg (decode code lab σ') w
  rcases Nat.eq_zero_or_pos (m * Fintype.card R) with hM | hM
  · have : (P.compose code lab).dist σ' w = 0 := by
      unfold dist prob
      have : Fintype.card (Fin m × (R × Fin (2 ^ b))) = 0 := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        rw [← mul_assoc, hM, zero_mul]
      rw [this, Nat.cast_zero, div_zero]
    rw [this]
    have hc : (0 : ℝ) ≤ 3840 * N * Fintype.card E / (D * (m * Fintype.card R)) := by positivity
    nlinarith
  have hM' : (0 : ℝ) < m * Fintype.card R := by exact_mod_cast hM
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  -- the new distance as an average over the old copies
  have h₁ : (P.compose code lab).dist σ' w = (∑ j : Fin m × R,
      prob fun k : Fin (2 ^ b) => σ' (.inl (P.slot j, Fin.natAdd (2 ^ b) k)) 0 != w j.1) /
        (m * Fintype.card R) := by
    unfold dist
    rw [← prob_comp_equiv (Equiv.prodAssoc (Fin m) R (Fin (2 ^ b))), prob_prod]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rfl
  have h₂ : P.dist (decode code lab σ') w = (∑ j : Fin m × R,
      if lab (P.slot j) (decode code lab σ' (P.slot j)) != w j.1 then (1 : ℝ) else 0) /
        (m * Fintype.card R) := by
    unfold dist prob
    rw [natCast_card_filter]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hlab]
  have h₃ := sum_far_le (code := code) (lab := lab) σ' hD hN
  have h₄ := sum_rej_le (P := P) (code := code) (lab := lab) σ'
  have h₅ : ∑ j : Fin m × R,
      prob (fun k : Fin (2 ^ b) => σ' (.inl (P.slot j, Fin.natAdd (2 ^ b) k)) 0 != w j.1) ≤
      ∑ j : Fin m × R, (if lab (P.slot j) (decode code lab σ' (P.slot j)) != w j.1 then (1 : ℝ)
        else 0) + 2 * ∑ j, far code lab σ' (P.slot j) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => prob_label_ne_le σ' (P.slot j) (w j.1)
  rw [h₁, h₂, div_add' _ _ _ hM'.ne', div_le_div_iff_of_pos_right hM']
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hM'
    exact lt_irrefl 0 hM'
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hM'
    exact lt_irrefl 0 hM'
  have hcoef : 3840 * N * Fintype.card E / (D * (m * Fintype.card R)) *
      (P.compose code lab).unsat σ' * (m * Fintype.card R) =
        3840 * N * Fintype.card E * (P.compose code lab).unsat σ' / D := by
    field_simp
  rw [hcoef]
  have hfar : ∑ j, far code lab σ' (P.slot j) ≤
      320 * N * (6 * Fintype.card E * (P.compose code lab).unsat σ') / D := by
    rw [le_div_iff₀ hD']
    have : (320 * N : ℝ) * ∑ e, rej P code lab σ' e ≤
        320 * N * (6 * Fintype.card E * (P.compose code lab).unsat σ') :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    linarith
  have : 2 * (320 * N * (6 * Fintype.card E * (P.compose code lab).unsat σ') / D) =
      3840 * N * Fintype.card E * (P.compose code lab).unsat σ' / D := by
    ring
  linarith

/-- **One composition** (Dinur, Lemma 3.5, with proximity): the composed graph violates at least
`1/15360` of the violations of the decoding, and its copies move by at most
`3840 N |E| / (D m |R|)` times the new violations. -/
theorem compose_step [Fintype R] (hcode : Function.Injective code)
    (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) {D N : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, D ≤ #{e | P.src e = P.slot j}) (hN : ∀ v, #{j | P.slot j = v} ≤ N)
    (σ' : CVert V E b → Fin 6 → Bool) :
    1 / 15360 * min (P.unsat (decode code lab σ')) 1 ≤ (P.compose code lab).unsat σ' ∧
      ∀ w, (P.compose code lab).dist σ' w ≤ P.dist (decode code lab σ') w +
        3840 * N * Fintype.card E / (D * (m * Fintype.card R)) *
          (P.compose code lab).unsat σ' := by
  refine ⟨?_, dist_compose_le hlab hD0 hD hN σ'⟩
  have := unsat_decode_le (P := P) (lab := lab) hcode σ'
  have := min_le_left (P.unsat (decode code lab σ')) 1
  linarith

/-- **Composition keeps soundness.** -/
theorem Sound.compose [Fintype R] {S : (Fin m → Bool) → Prop} {ε α e : ℝ} (h : P.Sound S ε α)
    (hε : 0 ≤ ε) (he : ε ≤ e) (hα : α ≤ 1) (hcode : Function.Injective code)
    (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) {D N : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, D ≤ #{e | P.src e = P.slot j}) (hN : ∀ v, #{j | P.slot j = v} ≤ N) :
    (P.compose code lab).Sound S
      (1 / 15360 * ε / (1 + 1 / 15360 * e * (3840 * N * Fintype.card E /
        (D * (m * Fintype.card R))))) (1 / 15360 * α) :=
  h.of_step hε he (by norm_num) (by positivity) hα fun σ' =>
    ⟨decode code lab σ', compose_step hcode hlab hD0 hD hN σ'⟩

/-! ### Completeness -/

variable (code lab) in
/-- The joined blocks of the values of `σ` at the ends of an edge. -/
def honestInput (σ : V → A) (e : E) : Pt (tlen b) :=
  Fin.append (blk code (lab (P.src e)) (σ (P.src e))) (blk code (lab (P.tgt e)) (σ (P.tgt e)))

variable (code lab) in
/-- The honest assignment of the composed graph: the blocks of the values, the long codes of the
joined blocks, and the true answers to the tests. -/
def honest (σ : V → A) : CVert V E b → Fin 6 → Bool
  | .inl (v, k) => fun _ => blk code (lab v) (σ v) k
  | .inr (.inl (e, f)) => fun _ => decide (f (P.honestInput code lab σ e) = 1)
  | .inr (.inr (e, τ)) => view (P.honestInput code lab σ e)
      (fun f => decide (f (P.honestInput code lab σ e) = 1)) ∘ queries (P.edgePred code lab e) τ

omit [Nonempty A] [DecidableEq V] in
/-- **Composition keeps completeness.** -/
theorem Complete.compose [Fintype R] {S : (Fin m → Bool) → Prop} (h : P.Complete S)
    (hlab : ∀ j a, P.ext j a = lab (P.slot j) a) : (P.compose code lab).Complete S := by
  refine h.of_step fun σ w h₁ h₂ => ⟨P.honest code lab σ, ?_, ?_⟩
  · rw [unsat_eq_zero_iff] at h₁ ⊢
    rintro ⟨⟨e, τ⟩, i⟩
    have hz : P.edgePred code lab e (P.honestInput code lab σ e) = true := by
      simp only [edgePred, pred, decide_eq_true_eq]
      exact ⟨σ (P.src e), σ (P.tgt e), h₁ e, rfl⟩
    have hv := view_eq (P := P) (P.honest code lab σ) e (queries (P.edgePred code lab e) τ i)
    change (accept τ.1 (P.honest code lab σ (.inr (.inr (e, τ)))) &&
      (P.honest code lab σ (.inr (.inr (e, τ))) i ==
        P.honest code lab σ (P.qvert e (queries (P.edgePred code lab e) τ i)) 0)) = true
    rw [Bool.and_eq_true, beq_iff_eq]
    exact ⟨accept_code hz τ, hv⟩
  · rw [dist_eq_zero_iff] at h₂ ⊢
    rintro ⟨i, r, k⟩
    change blk code (lab (P.slot (i, r))) (σ (P.slot (i, r))) (Fin.natAdd (2 ^ b) k) = w i
    rw [blk, Fin.append_right, ← hlab]
    exact h₂ (i, r)

end CGraph

end TrulyConcurrentDebate.PCPP
