module

public import TrulyConcurrentDebate.PublicBound

/-!
# Alternating formulae and decision trees

The formulae of §3. "In a depth-`d` alternating formula we number the gate levels from the root,
alternating AND and OR. Inputs are literals or constants. Pad short paths with unary gates. The
bottom width `w` bounds the fan-in at level `d`, and `S` counts gates strictly above it."
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-! ### Gates -/

/-- A gate with inputs `p i`: an OR if `c` is true, and an AND if it is false. -/
def Gate (c : Bool) {ι : Type} (p : ι → Prop) : Prop := if c then ∃ i, p i else ∀ i, p i

section Gates

variable {c : Bool} {ι : Type} {p q : ι → Prop}

@[simp] theorem gate_true : Gate true p ↔ ∃ i, p i := Iff.rfl

@[simp] theorem gate_false : Gate false p ↔ ∀ i, p i := by simp [Gate]

theorem gate_congr (h : ∀ i, p i ↔ q i) : Gate c p ↔ Gate c q := by
  rw [show p = q from funext fun i => propext (h i)]

theorem not_gate : ¬ Gate c p ↔ Gate (!c) fun i => ¬ p i := by cases c <;> simp

theorem gate_sigma {κ : ι → Type} (p : ∀ i, κ i → Prop) :
    (Gate c fun x : Σ i, κ i => p x.1 x.2) ↔ Gate c fun i => Gate c (p i) := by
  cases c <;> simp [Sigma.exists, Sigma.forall]

theorem gate_unit (P : Prop) : (Gate c fun _ : Unit => P) ↔ P := by cases c <;> simp

end Gates

/-! ### Literals -/

namespace Source

variable {n : ℕ}

/-- The complement of a literal or constant. -/
def neg : Source n → Source n
  | const b => const !b
  | bit i c => bit i !c

@[simp] theorem eval_neg (x : Word n) (s : Source n) : s.neg.eval x = !s.eval x := by
  cases s with
  | const b => rfl
  | bit i c => exact Bool.xor_not _ _

/-- The variable of a literal. A constant has none. -/
def support : Source n → Finset (Fin n)
  | const _ => ∅
  | bit i _ => {i}

theorem card_support_le (s : Source n) : s.support.card ≤ 1 := by
  cases s <;> simp [support]

theorem eval_congr {x y : Word n} (s : Source n) (h : ∀ j ∈ s.support, x j = y j) :
    s.eval x = s.eval y := by
  cases s with
  | const b => rfl
  | bit i c => exact congrArg (xor · c) (h i (Finset.mem_singleton_self i))

theorem eval_bit_not (x : Word n) (i : Fin n) (b : Bool) :
    (bit i !b).eval x = true ↔ x i = b := by
  rw [eval]
  cases x i <;> cases b <;> simp

end Source

/-! ### Decision trees -/

namespace ReadTree

variable {n : ℕ} {T T' : Type}

/-- Run one rule, and then another that may depend on the answer. -/
def bind {m : ℕ} (f : T → ReadTree n T' m) : {k : ℕ} → ReadTree n T k → ReadTree n T' (m + k)
  | 0, t => f t
  | _ + 1, t => (t.1, fun b => bind f (t.2 b))

theorem eval_bind {m : ℕ} (f : T → ReadTree n T' m) (x : Word n) : {k : ℕ} →
    (t : ReadTree n T k) → (t.bind f).eval x = (f (t.eval x)).eval x
  | 0, _ => rfl
  | _ + 1, t => eval_bind f x (t.2 (x t.1))

/-- The accepting paths of a decision tree, each written as the list of its answers. -/
theorem exists_terms : {k : ℕ} → (t : ReadTree n Bool k) →
    ∃ (ι : Type) (_ : Fintype ι) (κ : ι → Type) (_ : ∀ i, Fintype (κ i))
      (l : ∀ i, κ i → Source n), (∀ i, Fintype.card (κ i) ≤ k) ∧
        ∀ x, t.eval x = true ↔ ∃ i, ∀ m, (l i m).eval x = true
  | 0, t => by
    change Bool at t
    refine ⟨PLift (t = true), inferInstance, fun _ => Empty, fun _ => inferInstance,
      fun _ => Empty.elim, fun _ => by simp, fun x => ⟨fun h => ⟨⟨h⟩, fun m => m.elim⟩, ?_⟩⟩
    rintro ⟨⟨h⟩, -⟩
    exact h
  | k + 1, t => by
    choose ι hι κ hκ l hcard hl using fun b => exists_terms (t.2 b)
    refine ⟨Σ b, ι b, inferInstance, fun i => Option (κ i.1 i.2), fun i => inferInstance,
      fun i m => m.elim (.bit t.1 !i.1) (l i.1 i.2), fun i => ?_, fun x => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ (hcard i.1 i.2)
    · refine (hl (x t.1) x).trans ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩
        refine ⟨⟨x t.1, i⟩, fun m => ?_⟩
        cases m with
        | none => exact (Source.eval_bit_not x t.1 _).mpr rfl
        | some m => exact hi m
      · rintro ⟨⟨b, i⟩, hi⟩
        obtain rfl : x t.1 = b := (Source.eval_bit_not x t.1 b).mp (hi none)
        exact ⟨i, fun m => hi (some m)⟩

end ReadTree

/-- `f` has a decision tree of depth at most `u`. -/
def HasTree {n : ℕ} (u : ℕ) (f : Word n → Prop) : Prop :=
  ∃ k ≤ u, ∃ t : ReadTree n Bool k, ∀ x, t.eval x = true ↔ f x

namespace HasTree

variable {n u u' : ℕ} {f g : Word n → Prop}

theorem mono (h : HasTree u f) (hu : u ≤ u') : HasTree u' f := by
  obtain ⟨k, hk, t, ht⟩ := h
  exact ⟨k, hk.trans hu, t, ht⟩

theorem congr (h : HasTree u f) (hfg : ∀ x, g x ↔ f x) : HasTree u g := by
  rwa [show g = f from funext fun x => propext (hfg x)]

theorem const (n : ℕ) (P : Prop) : HasTree (n := n) 0 fun _ => P := by
  classical
  exact ⟨0, le_rfl, (decide P : Bool), fun _ => decide_eq_true_iff⟩

theorem of_read {T : Type} (t : ReadTree n T u) (P : T → Prop) :
    HasTree u fun x => P (t.eval x) := by
  classical
  exact ⟨u, le_rfl, t.map fun a => decide (P a), fun x => by
    rw [ReadTree.eval_map, decide_eq_true_iff]⟩

theorem not (h : HasTree u f) : HasTree u fun x => ¬ f x := by
  obtain ⟨k, hk, t, ht⟩ := h
  refine ⟨k, hk, t.map (!·), fun x => ?_⟩
  change _ ↔ ¬ f x
  rw [ReadTree.eval_map, ← ht x]
  simp

theorem or (hf : HasTree u f) (hg : HasTree u' g) : HasTree (u + u') fun x => f x ∨ g x := by
  obtain ⟨k, hk, t, ht⟩ := hf
  obtain ⟨k', hk', t', ht'⟩ := hg
  refine ⟨k' + k, by omega, t.bind fun b => t'.map (b || ·), fun x => ?_⟩
  change _ ↔ f x ∨ g x
  rw [ReadTree.eval_bind, ReadTree.eval_map, ← ht x, ← ht' x, Bool.or_eq_true]

theorem exists_mem {ι : Type} (s : Finset ι) {F : ι → Word n → Prop}
    (h : ∀ i ∈ s, HasTree u (F i)) : HasTree (s.card * u) fun x => ∃ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ((const n False).mono (Nat.zero_le _)).congr fun x => by simp
  | insert i s hi ih =>
    refine (((h i (Finset.mem_insert_self i s)).or
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono ?_).congr fun x => by simp
    rw [Finset.card_insert_of_notMem hi]
    exact (by ring : u + s.card * u = (s.card + 1) * u).le

theorem comp_apply {h : ℕ} [NeZero h] (σ : Substitution h n) (hf : HasTree u f) :
    HasTree u fun x => f (σ.apply x) := by
  obtain ⟨k, hk, t, ht⟩ := hf
  exact ⟨k, hk, t.pullback σ, fun x => by rw [ReadTree.eval_pullback, ht]⟩

end HasTree

/-! ### Formulae -/

/-- `f` is computed by an alternating formula over literals and constants, with bottom width at
most `w`, depth `d`, an OR at the root if `c` is true and an AND if it is false, and at most `S`
gates strictly above the bottom level. -/
def HasFormula {n : ℕ} (w : ℕ) : ℕ → Bool → ℕ → (Word n → Prop) → Prop
  | 0, _, _, _ => False
  | 1, c, _, f => ∃ (ι : Type) (_ : Fintype ι) (l : ι → Source n), Fintype.card ι ≤ w ∧
      ∀ x, f x ↔ Gate c fun i => (l i).eval x = true
  | d + 2, c, S, f => ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℕ) (g : ι → Word n → Prop),
      (∀ i, HasFormula w (d + 1) (!c) (s i) (g i)) ∧ 1 + ∑ i, s i ≤ S ∧
        ∀ x, f x ↔ Gate c fun i => g i x

namespace HasFormula

variable {n w w' S S' : ℕ} {f g : Word n → Prop} {c : Bool}

theorem mono (hw : w ≤ w') : {d : ℕ} → {c : Bool} → {S S' : ℕ} → {f : Word n → Prop} → S ≤ S' →
    HasFormula w d c S f → HasFormula w' d c S' f
  | 1, _, _, _, _, _, ⟨ι, hι, l, hl, hf⟩ => ⟨ι, hι, l, hl.trans hw, hf⟩
  | _ + 2, _, _, _, _, hS, ⟨ι, hι, s, g, hg, hs, hf⟩ =>
    ⟨ι, hι, s, g, fun i => (hg i).mono hw le_rfl, hs.trans hS, hf⟩

theorem congr {d : ℕ} (h : HasFormula w d c S f) (hfg : ∀ x, g x ↔ f x) : HasFormula w d c S g := by
  rwa [show g = f from funext fun x => propext (hfg x)]

theorem one_le_size {d : ℕ} (h : HasFormula w (d + 2) c S f) : 1 ≤ S := by
  obtain ⟨ι, hι, s, g, -, hs, -⟩ := h
  omega

/-- "Push negations to the leaves." -/
theorem not : {d : ℕ} → {c : Bool} → {S : ℕ} → {f : Word n → Prop} → HasFormula w d c S f →
    HasFormula w d (!c) S fun x => ¬ f x
  | 1, _, _, _, ⟨ι, hι, l, hl, hf⟩ => ⟨ι, hι, fun i => (l i).neg, hl, fun x =>
      ((not_congr (hf x)).trans not_gate).trans (gate_congr fun i => by
        rw [Source.eval_neg]
        cases (l i).eval x <;> simp)⟩
  | _ + 2, _, _, _, ⟨ι, hι, s, g, hg, hs, hf⟩ =>
    ⟨ι, hι, s, fun i x => ¬ g i x, fun i => (hg i).not, hs,
      fun x => (not_congr (hf x)).trans not_gate⟩

theorem gate {d : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ} {F : ι → Word n → Prop}
    (h : ∀ i, HasFormula w (d + 1) (!c) (s i) (F i)) :
    HasFormula w (d + 2) c (1 + ∑ i, s i) fun x => Gate c fun i => F i x :=
  ⟨ι, inferInstance, s, F, h, le_rfl, fun _ => Iff.rfl⟩

/-- "Pad short paths with unary gates." -/
theorem pad {d : ℕ} (h : HasFormula w (d + 1) (!c) S f) : HasFormula w (d + 2) c (1 + S) f :=
  ((gate (ι := Unit) fun _ => h).congr fun _ => (gate_unit _).symm).mono le_rfl (by simp)

/-- A gate merges into a parent of the same type. -/
theorem merge {d : ℕ} {ι : Type} [Fintype ι] {F : ι → Word n → Prop}
    (h : ∀ i, HasFormula w (d + 2) c S (F i)) :
    HasFormula w (d + 2) c (1 + Fintype.card ι * S) fun x => Gate c fun i => F i x := by
  choose κ hκ s g hg hs hF using h
  refine ⟨Σ i, κ i, inferInstance, fun x => s x.1 x.2, fun x => g x.1 x.2, fun x => hg x.1 x.2,
    ?_, fun x => ?_⟩
  · rw [Fintype.sum_sigma]
    refine Nat.add_le_add_left ((Finset.sum_le_card_nsmul _ _ S fun i _ => ?_).trans_eq ?_) 1
    · exact (Nat.le_add_left _ 1).trans (hs i)
    · rw [Finset.card_univ, smul_eq_mul]
  · exact (gate_congr fun i => hF i x).trans (gate_sigma fun i j => g i j x).symm

/-- A satisfied term of a DNF certifies the value one. -/
theorem exists_certificate (h : HasFormula w 2 true S f) {y : Word n} (hy : f y) :
    ∃ C : Finset (Fin n), C.card ≤ w ∧ ∀ x, (∀ j ∈ C, x j = y j) → f x := by
  classical
  obtain ⟨ι, hι, s, g, hg, -, hf⟩ := h
  obtain ⟨i, hi⟩ := (hf y).mp hy
  obtain ⟨κ, hκ, l, hl, hgi⟩ := hg i
  refine ⟨Finset.univ.biUnion fun m => (l m).support, ?_, fun x hx => ?_⟩
  · refine (Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 1 fun m _ => (l m).card_support_le)).trans ?_
    simpa using hl
  · refine (hf x).mpr ⟨i, (hgi x).mpr (gate_false.mpr fun m => ?_)⟩
    rw [(l m).eval_congr fun j hj => hx j (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hj⟩)]
    exact gate_false.mp ((hgi y).mp hi) m

end HasFormula

/-! ### From decision trees to formulae -/

namespace HasTree

variable {n u : ℕ} {f : Word n → Prop}

/-- "Write each restricted CNF as a DNF of accepting paths, or a DNF as a CNF of rejecting
paths." -/
theorem hasFormula_two (h : HasTree u f) (c : Bool) : HasFormula u 2 c 1 f := by
  have dnf {f : Word n → Prop} (h : HasTree u f) : HasFormula u 2 true 1 f := by
    obtain ⟨k, hk, t, ht⟩ := h
    obtain ⟨ι, hι, κ, hκ, l, hl, hf⟩ := t.exists_terms
    refine ⟨ι, hι, fun _ => 0, fun i x => ∀ m, (l i m).eval x = true, fun i =>
      ⟨κ i, hκ i, l i, (hl i).trans hk, fun x => gate_false.symm⟩, by simp, fun x => ?_⟩
    rw [← ht, hf, gate_true]
  cases c
  · exact (dnf h.not).not.congr fun x => not_not.symm
  · exact dnf h

theorem hasFormula (h : HasTree u f) : (d : ℕ) → (c : Bool) → HasFormula u (d + 2) c (d + 1) f
  | 0, c => h.hasFormula_two c
  | d + 1, _ => (h.hasFormula d _).pad.mono le_rfl (by omega)

end HasTree

/-! ### Removing a level -/

/-- The combinatorial part of one switch. A formula of depth `d + 3` has at most `S` bottom
depth-two subformulae. If a restriction `τ` gives each of them a decision tree of depth at most `u`
then the restricted formula has depth `d + 2` and bottom width at most `u`. "Merge the outer gates
into their parents. This preserves the root type and adds only bottom gates, so the bound `S` still
holds." -/
theorem HasFormula.exists_collapse {n w : ℕ} : (d : ℕ) → {c : Bool} → {S : ℕ} →
    {f : Word n → Prop} → HasFormula w (d + 3) c S f →
      ∃ (ι : Type) (_ : Fintype ι) (φ : ι → Word n → Prop), Fintype.card ι ≤ S ∧
        (∀ i, ∃ c' S', HasFormula w 2 c' S' (φ i)) ∧ ∀ {h : ℕ} (τ : Word h → Word n) (u : ℕ),
          (∀ i, HasTree u fun x => φ i (τ x)) → HasFormula u (d + 2) c S fun x => f (τ x)
  | 0, c, S, f, ⟨ι, hι, s, g, hg, hs, hf⟩ => by
    refine ⟨ι, hι, g, ?_, fun i => ⟨_, _, hg i⟩, fun τ u h => ?_⟩
    · have := Finset.card_nsmul_le_sum Finset.univ s 1 fun i _ => (hg i).one_le_size
      rw [Finset.card_univ, smul_eq_mul, mul_one] at this
      exact this.trans ((Nat.le_add_left _ 1).trans hs)
    · choose κ hκ s' g' hg' hs' hF using fun i => (h i).hasFormula_two c
      refine ⟨Σ i, κ i, inferInstance, fun _ => 0, fun x => g' x.1 x.2, fun x => ?_, ?_,
        fun x => ?_⟩
      · exact (hg' x.1 x.2).mono le_rfl (by
          have := Finset.single_le_sum (f := s' x.1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ x.2)
          have := hs' x.1
          omega)
      · simp only [Finset.sum_const_zero]
        omega
      · exact (hf (τ x)).trans ((gate_congr fun i => hF i x).trans
          (gate_sigma fun i j => g' i j x).symm)
  | d + 1, c, S, f, ⟨ι, hι, s, g, hg, hs, hf⟩ => by
    choose κ hκ φ hcard hφ hcoll using fun i => (hg i).exists_collapse d
    refine ⟨Σ i, κ i, inferInstance, fun x => φ x.1 x.2, ?_, fun x => hφ x.1 x.2,
      fun τ u h => ?_⟩
    · rw [Fintype.card_sigma]
      exact (Finset.sum_le_sum fun i _ => hcard i).trans (by omega)
    · exact ⟨ι, hι, s, fun i x => g i (τ x), fun i => hcoll i τ u fun j => h ⟨i, j⟩, hs,
        fun x => hf (τ x)⟩

end TrulyConcurrentDebate
