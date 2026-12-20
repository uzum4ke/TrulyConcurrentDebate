module

public import TrulyConcurrentDebate.Machine.Compile
public import TrulyConcurrentDebate.Machine.Routine
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Polynomial time

`PolyTime f` says that a program computes `f` on coded inputs within a fixed power of the input
length. `Feasible f` is the same notion for commands and for functions that may also read the
memory, which makes it the "poly" of both the second and the third claim of Proposition 7.3. The
second claim has no memory, and in the third the input is the polylogarithmic transcript.

This file proves that `Feasible` is closed under composition, pairing, case distinction, bounded
iteration and memory lookups.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

/-! ### Polynomial bounds -/

/-- A bound by a fixed power. The `+ 2` makes the powers grow from the start. -/
def Poly (b : ℕ → ℕ) : Prop := ∃ k, ∀ n, b n ≤ (n + 2) ^ k

namespace Poly

variable {b c : ℕ → ℕ}

theorem mono (h : Poly c) (hb : ∀ n, b n ≤ c n) : Poly b :=
  h.imp fun _ h n => (hb n).trans (h n)

theorem pow (k : ℕ) : Poly fun n => (n + 2) ^ k := ⟨k, fun _ => le_rfl⟩

theorem const (m : ℕ) : Poly fun _ => m :=
  ⟨m, fun n => (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left (by omega) m)⟩

theorem id : Poly fun n => n := ⟨1, fun n => by simp⟩

theorem mul (hb : Poly b) (hc : Poly c) : Poly fun n => b n * c n := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  exact ⟨k + l, fun n => (Nat.mul_le_mul (hk n) (hl n)).trans_eq (pow_add _ _ _).symm⟩

theorem add (hb : Poly b) (hc : Poly c) : Poly fun n => b n + c n := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  refine ⟨k + l + 1, fun n => ?_⟩
  have h₁ : (n + 2) ^ k ≤ (n + 2) ^ (k + l) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : (n + 2) ^ l ≤ (n + 2) ^ (k + l) := Nat.pow_le_pow_right (by omega) (by omega)
  calc b n + c n ≤ (n + 2) ^ (k + l) * 2 := by have := hk n; have := hl n; omega
    _ ≤ (n + 2) ^ (k + l) * (n + 2) := Nat.mul_le_mul_left _ (by omega)

theorem comp (hb : Poly b) (hc : Poly c) : Poly fun n => b (c n) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨l, hl⟩ := hc
  refine ⟨(l + 2) * k, fun n => (hk _).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ k
  have h₁ : 1 ≤ (n + 2) ^ l := Nat.one_le_pow _ _ (by omega)
  have h₂ : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ n + 2 by omega) 2
  calc c n + 2 ≤ (n + 2) ^ l * 4 := by have := hl n; omega
    _ ≤ (n + 2) ^ l * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h₂
    _ = (n + 2) ^ (l + 2) := (pow_add _ _ _).symm

end Poly

/-! ### Codes -/

/-- A type whose elements are written as words. -/
class Coded (α : Type) where
  /-- The word for an element. -/
  enc : α → List Bool
  enc_injective : Function.Injective enc

export Coded (enc)

/-- The length of the code of an element. -/
def size {α : Type} [Coded α] (a : α) : ℕ := (enc a).length

/-- The unit type has the empty word. -/
instance : Coded Unit := ⟨fun _ => [], fun _ _ _ => rfl⟩

instance {α β : Type} [Coded α] [Coded β] : Coded (α × β) :=
  ⟨fun x => pack (enc x.1) (enc x.2), fun x y h => by
    obtain ⟨h₁, h₂⟩ := pack_inj.mp h
    exact Prod.ext (Coded.enc_injective h₁) (Coded.enc_injective h₂)⟩

/-- The code of an alternative starts with a bit that says which one it is. -/
instance {α β : Type} [Coded α] [Coded β] : Coded (α ⊕ β) :=
  ⟨Sum.elim (fun a => false :: enc a) (fun b => true :: enc b), by
    rintro (a | a) (b | b) h
    · exact congrArg _ (Coded.enc_injective (List.cons.inj h).2)
    · exact absurd (List.cons.inj h).1 (by simp)
    · exact absurd (List.cons.inj h).1 (by simp)
    · exact congrArg _ (Coded.enc_injective (List.cons.inj h).2)⟩

instance : Coded Bool := ⟨fun b => [b], fun _ _ h => (List.cons.inj h).1⟩

instance {α : Type} [Coded α] : Coded (Option α) :=
  ⟨fun o => o.elim [false] fun a => true :: enc a, by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd (List.cons.inj h).1 (by simp)
    · exact absurd (List.cons.inj h).1 (by simp)
    · exact congrArg _ (Coded.enc_injective (List.cons.inj h).2)⟩

/-- Numbers are written in unary. Numbers in binary are lists of bits. -/
instance : Coded ℕ := ⟨fun n => List.replicate n true ++ [false], fun m n h => by
  simpa using congrArg List.length h⟩

/-- The code of a list. -/
def encList {α : Type} [Coded α] : List α → List Bool
  | [] => [false]
  | a :: l => true :: pack (enc a) (encList l)

instance {α : Type} [Coded α] : Coded (List α) := ⟨encList, fun l => by
  induction l with
  | nil =>
    rintro (_ | ⟨b, l'⟩) h
    · rfl
    · exact absurd (List.cons.inj h).1 (by simp)
  | cons a l ih =>
    rintro (_ | ⟨b, l'⟩) h
    · exact absurd (List.cons.inj h).1 (by simp)
    · obtain ⟨h₁, h₂⟩ := pack_inj.mp (List.cons.inj h).2
      rw [Coded.enc_injective h₁, ih h₂]⟩

/-- A word that is its own code. Programs read their inputs, addresses and tables in this form. -/
structure Raw where
  word : List Bool

instance : Coded Raw := ⟨Raw.word, fun ⟨_⟩ ⟨_⟩ h => congrArg Raw.mk h⟩

section Size

variable {α β : Type} [Coded α] [Coded β]

@[simp] theorem size_unit (u : Unit) : size u = 0 := rfl
@[simp] theorem size_bool (b : Bool) : size b = 1 := rfl
@[simp] theorem size_nat (n : ℕ) : size n = n + 1 := by simp [size, enc]
@[simp] theorem size_raw (w : List Bool) : size (Raw.mk w) = w.length := rfl
@[simp] theorem size_prod (a : α) (b : β) : size (a, b) = 2 * size a + size b + 1 :=
  length_pack _ _
theorem size_prod' (x : α × β) : size x = 2 * size x.1 + size x.2 + 1 := size_prod _ _
@[simp] theorem size_inl (a : α) : size (.inl a : α ⊕ β) = size a + 1 := rfl
@[simp] theorem size_inr (b : β) : size (.inr b : α ⊕ β) = size b + 1 := rfl
@[simp] theorem size_none : size (none : Option α) = 1 := rfl
@[simp] theorem size_some (a : α) : size (some a) = size a + 1 := rfl
@[simp] theorem size_nil : size ([] : List α) = 1 := rfl
@[simp] theorem size_cons (a : α) (l : List α) : size (a :: l) = 2 * size a + size l + 2 := by
  change (true :: pack (enc a) (encList l)).length = _
  rw [List.length_cons, length_pack]
  rfl

theorem size_list (l : List α) : size l = (l.map fun a => 2 * size a + 2).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem length_le_size (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega

theorem size_le_of_mem {l : List α} {a : α} (h : a ∈ l) : size a ≤ size l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp; omega
    · have := ih h
      simp
      omega

/-- The size of a list with entries of bounded size. -/
theorem size_list_le {l : List α} {m : ℕ} (h : ∀ a ∈ l, size a ≤ m) :
    size l ≤ l.length * (2 * m + 2) + 1 := by
  rw [size_list]
  refine Nat.succ_le_succ ((List.sum_le_length_nsmul _ (2 * m + 2) ?_).trans_eq (by simp))
  simpa using fun a ha => h a ha

@[simp] theorem size_bits (w : List Bool) : size w = 4 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]; omega

end Size

/-! ### Feasible functions -/

variable {α β γ δ σ : Type} [Coded α] [Coded β] [Coded γ] [Coded δ] [Coded σ]

/-- The function is computed by a command in a number of steps bounded by a fixed power of the size
of its argument. It may depend on the memory. The program and the power do not. -/
@[fun_prop]
def Feasible (f : Memory × α → β) : Prop :=
  ∃ (c : Command) (k : ℕ), ∀ mem ω a, Runs mem c ((size a + 2) ^ k) (st [enc a] ω)
    (st [enc (f (mem, a))] ω)

theorem Feasible.of_poly {f : Memory × α → β} {b : ℕ → ℕ} (hb : Poly b) (c : Command)
    (h : ∀ mem ω a, Runs mem c (b (size a)) (st [enc a] ω) (st [enc (f (mem, a))] ω)) :
    Feasible f := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨c, k, fun mem ω a => (h mem ω a).mono (hk _)⟩

/-- **Polynomial time**. A program computes the function on every input `a` within a fixed power of
the size of `a`, whatever the memory and the coins are. -/
def PolyTime (f : α → β) : Prop :=
  ∃ (p : Program) (k : ℕ), ∀ mem ω a, p.Outputs mem (enc a) ω ((size a + 2) ^ k) (enc (f a))

/-- Polynomial time with random access to the memory. -/
def PolyTimeWithAccess (f : Memory × α → β) : Prop :=
  ∃ (p : Program) (k : ℕ), ∀ mem ω a,
    p.Outputs mem (enc a) ω ((size a + 2) ^ k) (enc (f (mem, a)))

theorem Feasible.polyTimeWithAccess {f : Memory × α → β} (h : Feasible f) :
    PolyTimeWithAccess f := by
  obtain ⟨c, k, h⟩ := h
  obtain ⟨p, K, hp⟩ := exists_program_of_command c
  have hb : Poly fun n => K * (n + (n + 2) ^ k + 1) ^ 2 := by
    have h₁ := (Poly.id.add (.pow k)).add (.const 1)
    exact ((Poly.const K).mul (h₁.mul h₁)).mono fun n => by rw [pow_two]
  obtain ⟨l, hl⟩ := hb
  refine ⟨p, l, fun mem ω a => ?_⟩
  obtain ⟨t, ht, h⟩ := h mem ω a
  rw [← input_eq_st] at h
  refine (hp mem _ ω t _ h).mono (le_trans ?_ (hl _))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [size] at ht ⊢; omega) 2)

theorem Feasible.polyTime {f : α → β} (h : Feasible fun x : Memory × α => f x.2) : PolyTime f :=
  h.polyTimeWithAccess

/-- A feasible function has values of polynomial size. -/
theorem Feasible.size_le {f : Memory × α → β} (h : Feasible f) :
    ∃ b, Poly b ∧ Monotone b ∧ ∀ x, size (f x) ≤ b (size x.2) := by
  obtain ⟨c, k, h⟩ := h
  refine ⟨fun n => n + (n + 2) ^ k, Poly.id.add (.pow k), fun m n hmn => ?_, fun x => ?_⟩
  · exact Nat.add_le_add hmn (Nat.pow_le_pow_left (by omega) k)
  · exact (h x.1 (fun _ => false) x.2).length_le 0

namespace Feasible

theorem of_eq {f g : Memory × α → β} (hf : Feasible f) (h : ∀ x, f x = g x) : Feasible g :=
  funext h ▸ hf

/-! ### Composition, constants and changes of code -/

/-- A function that does not change the code is computed by doing nothing. -/
theorem of_enc_eq {f : Memory × α → β} (h : ∀ x, enc (f x) = enc x.2) : Feasible f :=
  .of_poly (.const 1) .skip fun mem ω a => by rw [h]; exact .skip _

/-- The argument itself. -/
@[fun_prop]
theorem arg : Feasible fun x : Memory × α => x.2 := of_enc_eq fun _ => rfl

@[fun_prop]
theorem const (b : β) : Feasible fun _ : Memory × α => b := by
  have hb : Poly fun n => 2 * n + 1 + ((enc b).length + 1) :=
    (((Poly.const 2).mul .id).add (.const 1)).add (.const _)
  refine .of_poly hb (.seq (.clear 0) (.pushes 0 (enc b))) fun mem ω a => ?_
  have h₁ := runs_clear (mem := mem) 0 (st [enc a] ω)
  have h₂ := runs_pushes (mem := mem) 0 (enc b) ((st [enc a] ω).set 0 [])
  have h := h₁.seq h₂
  simpa [st_set, size] using h

/-- The composite of feasible functions. The outer one sees the same memory. -/
theorem comp {g : Memory × β → γ} {f : Memory × α → β} (hg : Feasible g) (hf : Feasible f) :
    Feasible fun x => g (x.1, f x) := by
  obtain ⟨b, hb, -, hfb⟩ := hf.size_le
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨d, l, hg⟩ := hg
  refine .of_poly (b := fun n => (n + 2) ^ k + (b n + 2) ^ l)
    ((Poly.pow k).add ((Poly.pow l).comp hb)) (.seq c d) fun mem ω a => ?_
  refine (hf mem ω a).seq ((hg mem ω _).mono ?_)
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (hfb (mem, a)) 2) l

/-- A change of code after a feasible function. -/
theorem recode {f : Memory × α → β} (hf : Feasible f) {g : Memory × α → γ}
    (h : ∀ x, enc (g x) = enc (f x)) : Feasible g := by
  obtain ⟨c, k, hf⟩ := hf
  exact ⟨c, k, fun mem ω a => by rw [h]; exact hf mem ω a⟩

/-! ### Pairs -/

@[fun_prop]
theorem pair {f : Memory × α → β} {g : Memory × α → γ} (hf : Feasible f) (hg : Feasible g) :
    Feasible fun x => (f x, g x) := by
  obtain ⟨b, hb, -, hfb⟩ := hf.size_le
  obtain ⟨b', hb', -, hgb⟩ := hg.size_le
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨d, l, hg⟩ := hg
  refine .of_poly (b := fun n => 5 * n + 2 + ((n + 2) ^ k + (4 * (n + b n) + 4 +
      ((n + 2) ^ l + (7 * (2 * b n + b' n + 1) + 6)))))
    ((((Poly.const 5).mul .id).add (.const 2)).add ((Poly.pow k).add
      ((((Poly.const 4).mul (Poly.id.add hb)).add (.const 4)).add ((Poly.pow l).add
        (((Poly.const 7).mul ((((Poly.const 2).mul hb).add hb').add (.const 1))).add
          (.const 6))))))
    (.seq .copy (.seq (c.shift 1) (.seq .swap (.seq (d.shift 1) .packing)))) fun mem ω a => ?_
  refine (runs_copy _ ω).seq (((hf mem ω a).shift [enc a] rfl).seq (((runs_swap _ _ ω).mono ?_).seq
    (((hg mem ω a).shift [enc (f (mem, a))] rfl).seq ((runs_packing _ _ ω).mono ?_))))
  · have := hfb (mem, a)
    simp only [size] at this ⊢
    omega
  · have h₁ := hfb (mem, a)
    have h₂ := hgb (mem, a)
    simp only [size, length_pack] at h₁ h₂ ⊢
    omega

@[fun_prop]
theorem fst {f : Memory × α → β × γ} (hf : Feasible f) : Feasible fun x => (f x).1 := by
  have h : Feasible fun x : Memory × (β × γ) => x.2.1 := by
    refine .of_poly (b := fun n => 5 * n + 5 + (2 * n + 1))
      ((((Poly.const 5).mul .id).add (.const 5)).add (((Poly.const 2).mul .id).add (.const 1)))
      (.seq .unpacking (.clear 1)) fun mem ω x => ?_
    have h₂ := runs_clear (mem := mem) 1 (st [enc x.1, enc x.2] ω)
    rw [st_set (by simp)] at h₂
    have e : st [enc x.1, []] ω = st [enc x.1] ω := st_ext (by rintro (_ | _ | r) <;> rfl) ω
    refine (runs_unpacking _ _ ω).seq ?_
    rw [← e]
    refine h₂.mono ?_
    have := size_prod' x
    simp only [size] at this ⊢
    simp
    omega
  exact h.comp hf

@[fun_prop]
theorem snd {f : Memory × α → β × γ} (hf : Feasible f) : Feasible fun x => (f x).2 := by
  have h : Feasible fun x : Memory × (β × γ) => x.2.2 := by
    refine .of_poly (b := fun n => 5 * n + 5 + (2 * n + 1 + (4 * n + 4)))
      ((((Poly.const 5).mul .id).add (.const 5)).add ((((Poly.const 2).mul .id).add (.const 1)).add
        (((Poly.const 4).mul .id).add (.const 4))))
      (.seq .unpacking (.seq (.clear 0) .swap)) fun mem ω x => ?_
    have h₂ := runs_clear (mem := mem) 0 (st [enc x.1, enc x.2] ω)
    rw [st_set (by simp)] at h₂
    have h₃ := runs_swap (mem := mem) [] (enc x.2) ω
    have e : st [enc x.2, []] ω = st [enc x.2] ω := st_ext (by rintro (_ | _ | r) <;> rfl) ω
    rw [e] at h₃
    have := size_prod' x
    simp only [size] at this
    refine (runs_unpacking _ _ ω).seq ((h₂.mono ?_).seq (h₃.mono ?_))
    · simp [size] at this ⊢
      omega
    · simp [size] at this ⊢
      omega
  exact h.comp hf

/-! ### Case distinction -/

/-- Two cases, with the rest of the data at hand in both. -/
theorem sumElim {f : Memory × (σ × α) → γ} {g : Memory × (σ × β) → γ} (hf : Feasible f)
    (hg : Feasible g) {e : Memory × δ → σ} {s : Memory × δ → α ⊕ β} (he : Feasible e)
    (hs : Feasible s) :
    Feasible fun x => Sum.elim (fun a => f (x.1, (e x, a))) (fun b => g (x.1, (e x, b))) (s x) := by
  have h : Feasible fun x : Memory × (σ × (α ⊕ β)) =>
      Sum.elim (fun a => f (x.1, (x.2.1, a))) (fun b => g (x.1, (x.2.1, b))) x.2.2 := by
    obtain ⟨c, k, hf⟩ := hf
    obtain ⟨d, l, hg⟩ := hg
    refine .of_poly (b := fun n => 5 * n + 5 + ((7 * n + 6) + ((n + 2) ^ k + (n + 2) ^ l) + 1))
      ((((Poly.const 5).mul .id).add (.const 5)).add (((((Poly.const 7).mul .id).add (.const 6)).add
        ((Poly.pow k).add (.pow l))).add (.const 1)))
      (.seq .unpacking (.pop 1 .skip (.seq .packing c) (.seq .packing d))) ?_
    rintro mem ω ⟨e, a | b⟩
    · refine (runs_unpacking _ _ ω).seq (Runs.pop_cons (b := false) (w := enc a) rfl ?_)
      rw [st_set (by simp)]
      refine ((runs_packing (enc e) (enc a) ω).mono ?_).seq ((hf mem ω (e, a)).mono ?_)
      · simp only [size_prod, size_inl, length_pack]
        simp only [size]
        omega
      · refine (Nat.pow_le_pow_left ?_ k).trans (Nat.le_add_right _ _)
        simp
    · refine (runs_unpacking _ _ ω).seq (Runs.pop_cons (b := true) (w := enc b) rfl ?_)
      rw [st_set (by simp)]
      refine ((runs_packing (enc e) (enc b) ω).mono ?_).seq ((hg mem ω (e, b)).mono ?_)
      · simp only [size_prod, size_inr, length_pack]
        simp only [size]
        omega
      · refine (Nat.pow_le_pow_left ?_ l).trans (Nat.le_add_left _ _)
        simp
  exact h.comp (he.pair hs)

/-! ### Iteration -/

/-- **Bounded loops**. A feasible function is applied once for each bit of a word, if the
intermediate results stay polynomial in the size of the input. -/
theorem foldBits {h : Memory × (Bool × σ) → σ} (hh : Feasible h) {u : Memory × α → Raw}
    {s : Memory × α → σ} (hu : Feasible u) (hs : Feasible s) {b : ℕ → ℕ} (hb : Poly b)
    (hsize : ∀ x, ∀ v, v <+: (u x).word →
      size (v.foldl (fun s b => h (x.1, (b, s))) (s x)) ≤ b (size x.2)) :
    Feasible fun x => (u x).word.foldl (fun s b => h (x.1, (b, s))) (s x) := by
  obtain ⟨m, hm, -, hum⟩ := hu.size_le
  obtain ⟨c₀, k₀, h₀⟩ := hu.pair hs
  obtain ⟨c, k, hh⟩ := hh
  let body (b : Bool) : Command := .seq (.pushes 0 [true, b, false]) c
  have hbody (mem : Memory) (ω : Coins) (b : Bool) (s : σ) : Runs mem (body b)
      (4 + (size s + 3 + 2) ^ k) (st [enc s] ω) (st [enc (h (mem, (b, s)))] ω) := by
    have h₁ := runs_pushes (mem := mem) 0 [true, b, false] (st [enc s] ω)
    rw [st_set (by simp)] at h₁
    refine h₁.seq ((hh mem ω (b, s)).mono (Nat.pow_le_pow_left ?_ k))
    simp
    omega
  have hloop (mem : Memory) (ω : Coins) (B : ℕ) (w : List Bool) (s : σ)
      (hB : ∀ v, v <+: w → size (v.foldl (fun s b => h (mem, (b, s))) s) ≤ B) :
      Runs mem (.loop 0 ((body false).shift 1) ((body true).shift 1))
        (w.length * (5 + (B + 5) ^ k) + 1) (st [w, enc s] ω)
          (st [[], enc (w.foldl (fun s b => h (mem, (b, s))) s)] ω) := by
    induction w generalizing s with
    | nil => exact (Runs.loop_empty rfl).mono (by omega)
    | cons b w ih =>
      have h₁ := ((hbody mem ω b s).mono (Nat.add_le_add_left (Nat.pow_le_pow_left
        (Nat.add_le_add_right (hB [] (List.nil_prefix)) 5) k) 4)).shift [w] rfl
      have h₂ := ih (h (mem, (b, s))) fun v hv => hB (b :: v) (List.cons_prefix_cons.mpr ⟨rfl, hv⟩)
      have e : (st [b :: w, enc s] ω).set 0 w = st [w, enc s] ω := by
        rw [st_set (by simp)]
        rfl
      refine (Runs.loop_cons rfl (by rw [e]; cases b <;> exact h₁) h₂).mono ?_
      rw [List.length_cons]
      linarith
  refine .of_poly (b := fun l => (l + 2) ^ k₀ + (5 * (2 * m l + b l + 1) + 5 +
      (m l * (5 + (b l + 3 + 2) ^ k) + 1 + (4 * b l + 4))))
    ((Poly.pow k₀).add ((((Poly.const 5).mul ((((Poly.const 2).mul hm).add hb).add (.const 1))).add
      (.const 5)).add (((hm.mul ((Poly.const 5).add ((Poly.pow k).comp (hb.add (.const 3))))).add
        (.const 1)).add (((Poly.const 4).mul hb).add (.const 4)))))
    (.seq c₀ (.seq .unpacking (.seq (.loop 0 ((body false).shift 1) ((body true).shift 1)) .swap)))
      fun mem ω a => ?_
  have hu' := hum (mem, a)
  have hb₀ := hsize (mem, a) [] List.nil_prefix
  have hbn := hsize (mem, a) _ List.prefix_rfl
  have h₃ := runs_swap (mem := mem) [] (enc ((u (mem, a)).word.foldl
    (fun s b => h (mem, (b, s))) (s (mem, a)))) ω
  have e (w : List Bool) : st [w, []] ω = st [w] ω := st_ext (by rintro (_ | _ | r) <;> rfl) ω
  rw [e] at h₃
  refine (h₀ mem ω a).seq (((runs_unpacking _ _ ω).mono ?_).seq
    (((hloop mem ω (b (size a)) _ _ (hsize (mem, a))).mono ?_).seq (h₃.mono ?_)))
  · simp only [size, length_pack] at hb₀ hu' ⊢
    simp only [List.foldl_nil] at hb₀
    omega
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ hu')
  · simp only [size] at hbn ⊢
    simp only [List.length_nil]
    omega

/-! ### Raw words -/

/-- The code of a value, as a word. -/
theorem toRaw {f : Memory × α → β} (hf : Feasible f) : Feasible fun x => Raw.mk (enc (f x)) :=
  hf.recode fun _ => rfl

/-- A bit in front of a word. -/
theorem rawCons {b : Memory × α → Bool} {w : Memory × α → Raw} (hb : Feasible b)
    (hw : Feasible w) : Feasible fun x => Raw.mk (b x :: (w x).word) := by
  have h : Feasible fun x : Memory × (Bool × Raw) => Raw.mk (x.2.1 :: x.2.2.word) := by
    refine .of_poly (.const 5) (.pop 0 .skip .skip (.pop 0 .skip
      (.pop 0 .skip (.push 0 false) .skip) (.pop 0 .skip (.push 0 true) .skip)))
      fun mem ω ⟨b, ⟨w⟩⟩ => ?_
    refine ((Runs.pop_cons (n := 3) (b := true) (w := b :: false :: w) rfl ?_)).mono (by omega)
    rw [st_set (by simp)]
    refine Runs.pop_cons (n := 2) (b := b) (w := false :: w) rfl ?_
    rw [st_set (by simp)]
    have h (b : Bool) : Runs mem (.pop 0 .skip (.push 0 b) .skip) 2 (st [false :: w] ω)
        (st [b :: w] ω) := by
      refine Runs.pop_cons (n := 1) (b := false) (w := w) rfl ?_
      have := Runs.push (mem := mem) 0 b (st [w] ω)
      simpa [st_set] using this
    cases b
    · exact h false
    · exact h true
  exact h.comp (hb.pair hw)

/-! ### The memory -/

/-- **Table accesses**. The bit of the memory at an address written in binary. -/
@[fun_prop]
theorem lookup {w : Memory × α → Raw} (hw : Feasible w) :
    Feasible fun x => x.1 (value (w x).word) := by
  have h : Feasible fun x : Memory × Raw => x.1 (value x.2.word) := by
    refine .of_poly (b := fun n => 2 * n + 1 + 1 + 1)
      (((((Poly.const 2).mul .id).add (.const 1)).add (.const 1)).add (.const 1))
      (.lookup 0 (.seq (.clear 0) (.push 0 false)) (.seq (.clear 0) (.push 0 true)))
      fun mem ω ⟨w⟩ => .lookup ?_
    have h₁ (b : Bool) := (runs_clear (mem := mem) 0 (st [w] ω)).seq (.push 0 b _)
    change Runs mem (if mem (value w) then _ else _) _ (st [w] ω) (st [[mem (value w)]] ω)
    cases mem (value w)
    · simpa [st_set] using h₁ false
    · simpa [st_set] using h₁ true
  exact h.comp hw

end Feasible

end TrulyConcurrentDebate.Machine
