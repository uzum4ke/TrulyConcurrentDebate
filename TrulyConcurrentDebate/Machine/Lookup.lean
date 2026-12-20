module

public import TrulyConcurrentDebate.Machine.Library
public import Mathlib.Data.Set.Finite.List

/-!
# Lookup in a fixed table

A function of a value whose code has bounded size takes only finitely many arguments. A program
for it looks the argument up in a fixed table of the arguments and the values. The table may be
any finite list, also one that is not computable, which is what makes the constants of the rounds
of `Amplification.lean` and their numberings usable in polynomial time.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-- There are finitely many values with codes of bounded length. -/
theorem finite_size_le (B : ℕ) : {c : γ | size c ≤ B}.Finite :=
  (List.finite_length_le Bool B).preimage (Set.injOn_of_injective Coded.enc_injective)

namespace Feasible

/-- **Bounded lookup**: a function of values of bounded size is feasible. -/
theorem bounded [Inhabited β] {u : Memory × α → γ} (hu : Feasible u) (φ : γ → β) (B : ℕ)
    (hB : ∀ x, Machine.size (u x) ≤ B) : Feasible fun x => φ (u x) := by
  classical
  let table : List (γ × β) := (finite_size_le (γ := γ) B).toFinset.toList.map fun c => (c, φ c)
  have hp : Feasible fun y : Memory × (α × (γ × β)) => decide (y.2.2.1 = u (y.1, y.2.1)) :=
    decide_eq (by fun_prop) (hu.comp (f := fun y : Memory × (α × (γ × β)) => y.2.1) (by fun_prop))
  have h : Feasible fun x =>
      ((table.find? fun pr => decide (pr.1 = u x)).map Prod.snd).getD default :=
    optionGetD (optionMap (find? (p := fun x pr => decide (pr.1 = u x)) hp (const table))
      (by fun_prop)) (const _)
  refine h.of_eq fun x => ?_
  have hmem : (u x, φ (u x)) ∈ table := by simp [table, hB x]
  obtain ⟨pr, hpr⟩ : ∃ pr, table.find? (fun pr => decide (pr.1 = u x)) = Option.some pr :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp⟩)
  have h₁ := List.find?_some hpr
  have h₂ := List.mem_of_find?_eq_some hpr
  simp only [table, List.mem_map] at h₂
  obtain ⟨c, -, rfl⟩ := h₂
  simp only [decide_eq_true_eq] at h₁
  rw [hpr]
  simp [h₁]

/-- A function of the input, under a binder of a list operation. -/
theorem under {δ : Type} [Coded δ] {f : Memory × α → β} (hf : Feasible f) :
    Feasible fun y : Memory × (α × δ) => f (y.1, y.2.1) :=
  hf.comp (f := fun y : Memory × (α × δ) => y.2.1) (by fun_prop)

/-- Two arguments of bounded size. -/
theorem bounded₂ [Inhabited β] {δ : Type} [Coded δ] {u : Memory × α → γ} {v : Memory × α → δ}
    (hu : Feasible u) (hv : Feasible v) (φ : γ → δ → β) (B C : ℕ)
    (hB : ∀ x, Machine.size (u x) ≤ B) (hC : ∀ x, Machine.size (v x) ≤ C) :
    Feasible fun x => φ (u x) (v x) :=
  (hu.pair hv).bounded (fun c => φ c.1 c.2) (2 * B + C + 1) fun x => by
    rw [size_prod]
    have := hB x
    have := hC x
    omega

end Feasible

/-! ### Values of finite types -/

/-- A value of a finite type, coded by its number. -/
structure FCode (X : Type) where
  /-- The value. -/
  val : X

namespace FCode

variable {X : Type} [Fintype X]

noncomputable instance : Coded (FCode X) where
  enc x := enc (Fintype.equivFin X x.val).val
  enc_injective x y h := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    have h' : (Fintype.equivFin X x).val = (Fintype.equivFin X y).val := Coded.enc_injective h
    exact congrArg FCode.mk ((Fintype.equivFin X).injective (Fin.ext h'))

instance [Inhabited X] : Inhabited (FCode X) := ⟨⟨default⟩⟩

theorem size_le (x : FCode X) : Machine.size x ≤ Fintype.card X := by
  change Machine.size (Fintype.equivFin X x.val).val ≤ _
  rw [size_nat]
  exact (Fintype.equivFin X x.val).isLt

/-- The value with a given number, counted modulo the size of the type. -/
noncomputable def ofIdx [Nonempty X] (n : ℕ) : FCode X :=
  ⟨(Fintype.equivFin X).symm ⟨n % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩⟩

/-- The number of a value. -/
noncomputable def idx (x : FCode X) : ℕ := (Fintype.equivFin X x.val).val

theorem idx_lt (x : FCode X) : x.idx < Fintype.card X := (Fintype.equivFin X x.val).isLt

theorem ofIdx_idx [Nonempty X] (x : FCode X) : ofIdx x.idx = x := by
  obtain ⟨x⟩ := x
  simp [ofIdx, idx, Nat.mod_eq_of_lt (Fintype.equivFin X x).isLt]

theorem ofIdx_val [Nonempty X] {n : ℕ} (h : n < Fintype.card X) :
    (ofIdx n : FCode X).val = (Fintype.equivFin X).symm ⟨n, h⟩ := by
  simp [ofIdx, Nat.mod_eq_of_lt h]

omit [Fintype X] in
/-- The value with a given number in a numbering, counted modulo its size. -/
def ofEquiv {N : ℕ} (e : X ≃ Fin N) (hN : 0 < N) (n : ℕ) : FCode X :=
  ⟨e.symm ⟨n % N, Nat.mod_lt _ hN⟩⟩

omit [Fintype X] in
theorem ofEquiv_apply {N : ℕ} (e : X ≃ Fin N) (hN : 0 < N) (x : X) :
    ofEquiv e hN (e x).val = ⟨x⟩ := by
  simp [ofEquiv, Nat.mod_eq_of_lt (e x).isLt]

end FCode

namespace Feasible

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A function of a value of a finite type. -/
theorem fcode [Inhabited β] {u : Memory × α → FCode X} (hu : Feasible u) (φ : X → β) :
    Feasible fun x => φ (u x).val :=
  hu.bounded (fun c => φ c.val) _ fun _ => FCode.size_le _

/-- A function of two values of finite types. -/
theorem fcode₂ [Inhabited β] {u : Memory × α → FCode X} {v : Memory × α → FCode Y}
    (hu : Feasible u) (hv : Feasible v) (φ : X → Y → β) :
    Feasible fun x => φ (u x).val (v x).val :=
  bounded₂ hu hv (fun a b => φ a.val b.val) _ _ (fun _ => FCode.size_le _)
    fun _ => FCode.size_le _

/-- A function of three values of finite types. -/
theorem fcode₃ [Inhabited β] {u : Memory × α → FCode X} {v : Memory × α → FCode Y}
    {w : Memory × α → FCode Z} (hu : Feasible u) (hv : Feasible v) (hw : Feasible w)
    (φ : X → Y → Z → β) : Feasible fun x => φ (u x).val (v x).val (w x).val :=
  bounded₂ hu (hv.pair hw) (fun a b => φ a.val b.1.val b.2.val) _ (2 * Fintype.card Y +
    Fintype.card Z + 1) (fun _ => FCode.size_le _) fun x => by
      rw [size_prod]
      have := FCode.size_le (v x)
      have := FCode.size_le (w x)
      omega

/-- A value of a finite type from its number. -/
theorem ofIdx [Nonempty X] {n : Memory × α → ℕ} (hn : Feasible n) :
    Feasible fun x => (FCode.ofIdx (n x) : FCode X) := by
  have h : Feasible fun x => n x % Fintype.card X := hn.mod (const _)
  have : Inhabited (FCode X) := ⟨FCode.ofIdx 0⟩
  refine (h.bounded (fun k => (FCode.ofIdx k : FCode X)) (Fintype.card X) fun x => ?_).of_eq
    fun x => ?_
  · rw [size_nat]
    exact Nat.mod_lt _ Fintype.card_pos
  · simp [FCode.ofIdx]

/-- A value from its number in a numbering. -/
theorem ofEquiv {N : ℕ} (e : X ≃ Fin N) (hN : 0 < N) {n : Memory × α → ℕ}
    (hn : Feasible n) : Feasible fun x => FCode.ofEquiv e hN (n x) := by
  have h : Feasible fun x => n x % N := hn.mod (const _)
  have : Inhabited (FCode X) := ⟨FCode.ofEquiv e hN 0⟩
  refine (h.bounded (fun k => FCode.ofEquiv e hN k) N fun x => ?_).of_eq fun x => ?_
  · rw [size_nat]
    exact Nat.mod_lt _ hN
  · simp [FCode.ofEquiv]

/-- The number of a value of a finite type. -/
theorem idx {u : Memory × α → FCode X} (hu : Feasible u) : Feasible fun x => (u x).idx :=
  hu.bounded (fun c => c.idx) _ fun _ => FCode.size_le _

/-- A function of a number below a bound. -/
theorem below [Inhabited β] {n : Memory × α → ℕ} (hn : Feasible n) (B : ℕ) (hB : ∀ x, n x < B)
    (φ : ℕ → β) : Feasible fun x => φ (n x) :=
  hn.bounded φ B fun x => by rw [size_nat]; exact hB x

end Feasible

end TrulyConcurrentDebate.Machine
