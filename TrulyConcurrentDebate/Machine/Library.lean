module

public import TrulyConcurrentDebate.Machine.Feasible
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PSub
import Mathlib.Tactic.Ring

/-!
# A library of feasible functions

Booleans, options, unary numbers and lists. The lemmas are registered with `fun_prop`, which then
proves most statements `Feasible f` by the form of `f`.
-/

@[expose] public section

namespace TrulyConcurrentDebate.Machine

variable {α β γ δ σ : Type} [Coded α] [Coded β] [Coded γ] [Coded δ] [Coded σ]

namespace Feasible

/-! ### Booleans and options -/

@[fun_prop]
theorem cond {c : Memory × α → Bool} {f g : Memory × α → β} (hc : Feasible c) (hf : Feasible f)
    (hg : Feasible g) : Feasible fun x => bif c x then f x else g x := by
  let s (x : Memory × α) : Unit ⊕ Unit := bif c x then .inr () else .inl ()
  have hs : Feasible s := hc.recode fun x => by
    cases h : c x <;> simp [s, h, enc]
  have hf' : Feasible fun y : Memory × (α × Unit) => f (y.1, y.2.1) := hf.comp arg.fst
  have hg' : Feasible fun y : Memory × (α × Unit) => g (y.1, y.2.1) := hg.comp arg.fst
  refine (hg'.sumElim hf' arg hs).of_eq fun x => ?_
  cases h : c x <;> simp [s, h]

@[fun_prop]
theorem optionElim {o : Memory × α → Option β} {n : Memory × α → γ} {g : Memory × α → β → γ}
    (ho : Feasible o) (hn : Feasible n)
    (hg : Feasible fun y : Memory × (α × β) => g (y.1, y.2.1) y.2.2) :
    Feasible fun x => (o x).elim (n x) (g x) := by
  let s (x : Memory × α) : Unit ⊕ β := (o x).elim (.inl ()) .inr
  have hs : Feasible s := ho.recode fun x => by
    cases h : o x <;> simp [s, h, enc]
  have hn' : Feasible fun y : Memory × (α × Unit) => n (y.1, y.2.1) := hn.comp arg.fst
  refine (hn'.sumElim hg arg hs).of_eq fun x => ?_
  cases h : o x <;> simp [s, h]

@[fun_prop]
theorem some {f : Memory × α → β} (hf : Feasible f) : Feasible fun x => Option.some (f x) := by
  have h : Feasible fun x => (Sum.inr (f x) : Unit ⊕ β) := by
    have h₀ : Feasible fun x : Memory × α => (Raw.mk (true :: (Raw.mk (enc (f x))).word)) :=
      (const true).rawCons hf.toRaw
    exact h₀.recode fun x => rfl
  exact h.recode fun _ => rfl

@[fun_prop]
theorem optionMap {o : Memory × α → Option β} {g : Memory × α → β → γ} (ho : Feasible o)
    (hg : Feasible fun y : Memory × (α × β) => g (y.1, y.2.1) y.2.2) :
    Feasible fun x => (o x).map (g x) := by
  have h : Feasible fun x => (o x).elim none fun a => Option.some (g x a) :=
    ho.optionElim (const none) hg.some
  exact h.of_eq fun x => by cases o x <;> rfl

@[fun_prop]
theorem optionGetD {o : Memory × α → Option β} {d : Memory × α → β} (ho : Feasible o)
    (hd : Feasible d) : Feasible fun x => (o x).getD (d x) := by
  have h : Feasible fun x => (o x).elim (d x) fun a => a := by fun_prop
  exact h.of_eq fun x => by cases o x <;> rfl

@[fun_prop]
theorem optionIsSome {o : Memory × α → Option β} (ho : Feasible o) :
    Feasible fun x => (o x).isSome := by
  have h : Feasible fun x => (o x).elim false fun _ => true := by fun_prop
  exact h.of_eq fun x => by cases o x <;> rfl

@[fun_prop]
theorem and {a b : Memory × α → Bool} (ha : Feasible a) (hb : Feasible b) :
    Feasible fun x => a x && b x := by
  have h : Feasible fun x => bif a x then b x else false := by fun_prop
  exact h.of_eq fun x => by cases a x <;> rfl

@[fun_prop]
theorem or {a b : Memory × α → Bool} (ha : Feasible a) (hb : Feasible b) :
    Feasible fun x => a x || b x := by
  have h : Feasible fun x => bif a x then true else b x := by fun_prop
  exact h.of_eq fun x => by cases a x <;> rfl

@[fun_prop]
theorem not {a : Memory × α → Bool} (ha : Feasible a) : Feasible fun x => !a x := by
  have h : Feasible fun x => bif a x then false else true := by fun_prop
  exact h.of_eq fun x => by cases a x <;> rfl

@[fun_prop]
theorem xor {a b : Memory × α → Bool} (ha : Feasible a) (hb : Feasible b) :
    Feasible fun x => Bool.xor (a x) (b x) := by
  have h : Feasible fun x => bif a x then !b x else b x := by fun_prop
  exact h.of_eq fun x => by cases a x <;> simp

@[fun_prop]
theorem ite {p : Memory × α → Prop} [∀ x, Decidable (p x)] {f g : Memory × α → β}
    (hp : Feasible fun x => decide (p x)) (hf : Feasible f) (hg : Feasible g) :
    Feasible fun x => if p x then f x else g x := by
  have h : Feasible fun x => bif decide (p x) then f x else g x := by fun_prop
  exact h.of_eq fun x => by by_cases hx : p x <;> simp [hx]

@[fun_prop]
theorem decide_eq_true {a : Memory × α → Bool} (ha : Feasible a) :
    Feasible fun x => decide (a x = true) := ha.of_eq fun x => by simp

@[fun_prop]
theorem decide_and {p q : Memory × α → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : Feasible fun x => decide (p x)) (hq : Feasible fun x => decide (q x)) :
    Feasible fun x => decide (p x ∧ q x) := (hp.and hq).of_eq fun x => by simp

@[fun_prop]
theorem decide_or {p q : Memory × α → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : Feasible fun x => decide (p x)) (hq : Feasible fun x => decide (q x)) :
    Feasible fun x => decide (p x ∨ q x) := (hp.or hq).of_eq fun x => by simp

@[fun_prop]
theorem decide_not {p : Memory × α → Prop} [∀ x, Decidable (p x)]
    (hp : Feasible fun x => decide (p x)) :
    Feasible fun x => decide (¬p x) := hp.not.of_eq fun x => by simp

/-! ### Iteration of a function -/

/-- A function iterated as often as the code of a value has bits. -/
theorem iterateSize {h : Memory × α → σ → σ} {s : Memory × α → σ} {u : Memory × α → β}
    (hh : Feasible fun y : Memory × (α × σ) => h (y.1, y.2.1) y.2.2) (hu : Feasible u)
    (hs : Feasible s) {b : ℕ → ℕ} (hb : Poly b)
    (hsize : ∀ x, ∀ i ≤ size (u x), size ((h x)^[i] (s x)) ≤ b (size x.2)) :
    Feasible fun x => (h x)^[size (u x)] (s x) := by
  have hstep : Feasible fun y : Memory × (Bool × (α × σ)) =>
      (y.2.2.1, h (y.1, y.2.2.1) y.2.2.2) :=
    (arg.snd.fst).pair (hh.comp (f := fun y : Memory × (Bool × (α × σ)) => y.2.2) arg.snd)
  have hfold (x : Memory × α) (v : List Bool) (s : σ) :
      v.foldl (fun (s : α × σ) _ => (s.1, h (x.1, s.1) s.2)) (x.2, s) =
        (x.2, (h x)^[v.length] s) := by
    induction v generalizing s with
    | nil => rfl
    | cons b v ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
  have := foldBits hstep hu.toRaw (arg.pair hs) (b := fun n => 2 * n + b n + 1)
    ((((Poly.const 2).mul .id).add hb).add (.const 1)) fun x v hv => by
      rw [hfold, size_prod]
      have := hsize x v.length hv.length_le
      omega
  refine this.snd.of_eq fun x => ?_
  rw [hfold]
  rfl

/-! ### Unary numbers -/

@[fun_prop]
theorem succ {n : Memory × α → ℕ} (hn : Feasible n) : Feasible fun x => n x + 1 := by
  have h : Feasible fun x => Option.some (n x) := by fun_prop
  exact h.recode fun _ => rfl

/-- A number is zero or a successor. -/
@[fun_prop]
theorem ppred {n : Memory × α → ℕ} (hn : Feasible n) : Feasible fun x => (n x).ppred :=
  hn.recode fun x => by
    rcases h : n x with _ | n
    · rfl
    · simp [enc, List.replicate_succ]

@[fun_prop]
theorem pred {n : Memory × α → ℕ} (hn : Feasible n) : Feasible fun x => n x - 1 := by
  have h : Feasible fun x => (n x).ppred.getD 0 := by fun_prop
  exact h.of_eq fun x => by cases n x <;> rfl

/-- **Counting loops**. -/
theorem iterate {h : Memory × α → σ → σ} {n : Memory × α → ℕ} {s : Memory × α → σ}
    (hh : Feasible fun y : Memory × (α × σ) => h (y.1, y.2.1) y.2.2) (hn : Feasible n)
    (hs : Feasible s) {b : ℕ → ℕ} (hb : Poly b)
    (hsize : ∀ x, ∀ i ≤ n x, size ((h x)^[i] (s x)) ≤ b (size x.2)) :
    Feasible fun x => (h x)^[n x] (s x) := by
  let H (x : Memory × α) (y : ℕ × σ) : ℕ × σ := y.1.ppred.elim y fun n => (n, h x y.2)
  have hH : Feasible fun y : Memory × (α × (ℕ × σ)) => H (y.1, y.2.1) y.2.2 := by
    have h₁ : Feasible fun z : Memory × ((α × (ℕ × σ)) × ℕ) => h (z.1, z.2.1.1) z.2.1.2.2 :=
      hh.comp (f := fun z : Memory × ((α × (ℕ × σ)) × ℕ) => (z.2.1.1, z.2.1.2.2)) (by fun_prop)
    exact optionElim (by fun_prop) (by fun_prop) (arg.snd.pair h₁)
  have hiter (x : Memory × α) (i n : ℕ) (s : σ) :
      (H x)^[i] (n, s) = (n - i, (h x)^[min i n] s) := by
    induction i generalizing n s with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      cases n with
      | zero =>
        change (H x)^[i] (0, s) = _
        simpa using ih 0 s
      | succ n =>
        change (H x)^[i] (n, h x s) = _
        rw [ih, Nat.succ_min_succ, Function.iterate_succ_apply, Nat.succ_sub_succ]
  obtain ⟨m, hm, -, hnm⟩ := hn.size_le
  have := iterateSize hH hn (hn.pair hs) (b := fun l => 2 * m l + b l + 1)
    ((((Poly.const 2).mul hm).add hb).add (.const 1)) fun x i _ => by
      have h₁ := hsize x (min i (n x)) (min_le_right _ _)
      have h₂ := hnm x
      rw [hiter, size_prod]
      simp only [size_nat] at h₂ ⊢
      omega
  refine this.snd.of_eq fun x => ?_
  rw [hiter, size_nat, min_eq_right (Nat.le_succ _)]

@[fun_prop]
theorem add {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => m x + n x := by
  obtain ⟨b, hb, -, h₁⟩ := hm.size_le
  obtain ⟨c, hc, -, h₂⟩ := hn.size_le
  have hit (i k : ℕ) : (fun k => k + 1)^[i] k = k + i := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ih]; omega
  have := iterate (h := fun _ k => k + 1) (by fun_prop) hn hm (b := fun l => b l + c l)
    (hb.add hc) fun x i hi => by
      have := h₁ x
      have := h₂ x
      rw [hit]
      simp only [size_nat] at *
      omega
  exact this.of_eq fun x => hit _ _

@[fun_prop]
theorem sub {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => m x - n x := by
  obtain ⟨b, hb, -, h₁⟩ := hm.size_le
  have hit (i k : ℕ) : (fun k => k - 1)^[i] k = k - i := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ih]; omega
  have := iterate (h := fun _ k => k - 1) (by fun_prop) hn hm hb fun x i hi => by
      have := h₁ x
      rw [hit]
      simp only [size_nat] at *
      omega
  exact this.of_eq fun x => hit _ _

@[fun_prop]
theorem mul {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => m x * n x := by
  obtain ⟨b, hb, -, h₁⟩ := hm.size_le
  obtain ⟨c, hc, -, h₂⟩ := hn.size_le
  have hit (m i k : ℕ) : (fun k => k + m)^[i] k = k + m * i := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ih]; ring
  have hm' : Feasible fun y : Memory × (α × ℕ) => m (y.1, y.2.1) := hm.comp arg.fst
  have := iterate (h := fun x k => k + m x) (arg.snd.add hm') hn (const 0)
    (b := fun l => b l * c l + 1) ((hb.mul hc).add (.const 1)) fun x i hi => by
      have h₁ := h₁ x
      have h₂ := h₂ x
      rw [hit, size_nat, zero_add]
      rw [size_nat] at h₁ h₂
      exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))
  exact this.of_eq fun x => by rw [hit, zero_add]

@[fun_prop]
theorem decide_le {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => decide (m x ≤ n x) := by
  have h : Feasible fun x => !(m x - n x).ppred.isSome := by fun_prop
  refine h.of_eq fun x => ?_
  by_cases hx : m x ≤ n x
  · simp [hx]
  · obtain ⟨k, hk⟩ : ∃ k, m x - n x = k + 1 := ⟨m x - n x - 1, by omega⟩
    simp [hk, hx]

@[fun_prop]
theorem decide_lt {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => decide (m x < n x) := by
  have h : Feasible fun x => decide (m x + 1 ≤ n x) := by fun_prop
  exact h

@[fun_prop]
theorem decide_natEq {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => decide (m x = n x) := by
  have h : Feasible fun x => decide (m x ≤ n x ∧ n x ≤ m x) := by fun_prop
  exact h.of_eq fun x => decide_eq_decide.mpr le_antisymm_iff.symm

@[fun_prop]
theorem max {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => Max.max (m x) (n x) := by
  have h : Feasible fun x => if m x ≤ n x then n x else m x := by fun_prop
  exact h.of_eq fun x => (max_def _ _).symm

@[fun_prop]
theorem min {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => Min.min (m x) (n x) := by
  have h : Feasible fun x => if m x ≤ n x then m x else n x := by fun_prop
  exact h.of_eq fun x => (min_def _ _).symm

/-- Division, by repeated subtraction. -/
@[fun_prop]
theorem div {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => m x / n x := by
  obtain ⟨b, hb, -, h₁⟩ := hm.size_le
  let H (d : ℕ) (y : ℕ × ℕ) : ℕ × ℕ := if d ≤ y.1 ∧ 0 < d then (y.1 - d, y.2 + 1) else y
  have hit (d i : ℕ) (y : ℕ × ℕ) : ((H d)^[i] y).1 ≤ y.1 ∧
      ((H d)^[i] y).1 + ((H d)^[i] y).2 * d = y.1 + y.2 * d ∧
        ((H d)^[i] y).2 ≤ y.2 + i ∧ (0 < d → ((H d)^[i] y).1 < d ∨ ((H d)^[i] y).1 + i ≤ y.1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (H d)^[i] y = z at ih
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
      by_cases hz : d ≤ z.1 ∧ 0 < d
      · simp only [H, hz, and_self, ite_true]
        refine ⟨by omega, ?_, by omega, fun _ => ?_⟩
        · rw [add_mul, one_mul]
          omega
        · have := h₄ hz.2
          omega
      · simp only [H, hz, ite_false]
        exact ⟨h₁, h₂, by omega, fun hd => .inl (by omega)⟩
  have hn' : Feasible fun y : Memory × (α × (ℕ × ℕ)) => n (y.1, y.2.1) := hn.comp arg.fst
  have hH : Feasible fun y : Memory × (α × (ℕ × ℕ)) => H (n (y.1, y.2.1)) y.2.2 :=
    ((hn'.decide_le arg.snd.fst).decide_and ((const 0).decide_lt hn')).ite
      ((arg.snd.fst.sub hn').pair arg.snd.snd.succ) arg.snd
  have := iterate (h := fun x => H (n x)) hH hm (hm.pair (const 0))
    (b := fun l => 2 * b l + b l + 1) ((((Poly.const 2).mul hb).add hb).add (.const 1))
    fun x i hi => by
      have := h₁ x
      obtain ⟨h₁, -, h₃, -⟩ := hit (n x) i (m x, 0)
      rw [size_prod', size_nat, size_nat]
      rw [size_nat] at this
      omega
  refine this.snd.of_eq fun x => ?_
  obtain ⟨-, h₂, h₃, h₄⟩ := hit (n x) (m x) (m x, 0)
  rcases Nat.eq_zero_or_pos (n x) with h₀ | h₀
  · have : (H 0)^[m x] (m x, 0) = (m x, 0) :=
      Function.iterate_fixed (by simp [H]) _
    simp [h₀, this]
  · rcases h₄ h₀ with h | h
    · rw [zero_mul, add_zero] at h₂
      exact (Nat.div_eq_of_lt_le (by omega) (by rw [add_mul, one_mul]; omega)).symm
    · have h₀' : ((H (n x))^[m x] (m x, 0)).1 = 0 := by
        have : ((H (n x))^[m x] (m x, 0)).1 + m x ≤ m x := h
        omega
      rw [h₀', zero_mul, add_zero, zero_add] at h₂
      exact (Nat.div_eq_of_eq_mul_left h₀ h₂.symm).symm

@[fun_prop]
theorem mod {m n : Memory × α → ℕ} (hm : Feasible m) (hn : Feasible n) :
    Feasible fun x => m x % n x := by
  have h : Feasible fun x => m x - n x * (m x / n x) := by fun_prop
  exact h.of_eq fun x => by have := Nat.div_add_mod (m x) (n x); omega

/-- A power of two, if it is below a feasible number. -/
theorem two_pow {n m : Memory × α → ℕ} (hn : Feasible n) (hm : Feasible m)
    (h : ∀ x, 2 ^ n x ≤ m x) : Feasible fun x => 2 ^ n x := by
  obtain ⟨b, hb, -, h₁⟩ := hm.size_le
  have hit (i k : ℕ) : (fun k => k * 2)^[i] k = k * 2 ^ i := by
    induction i generalizing k with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply, ih, pow_succ]; ring
  have := iterate (h := fun _ k => k * 2) (by fun_prop) hn (const 1) hb fun x i hi => by
      have h₁ := h₁ x
      have h₂ := h x
      have h₃ := Nat.pow_le_pow_right two_pos hi
      rw [hit, one_mul, size_nat]
      rw [size_nat] at h₁
      omega
  exact this.of_eq fun x => by rw [hit, one_mul]

/-- The bits of a unary number. -/
@[fun_prop]
theorem testBit {n i : Memory × α → ℕ} (hn : Feasible n) (hi : Feasible i) :
    Feasible fun x => (n x).testBit (i x) := by
  obtain ⟨b, hb, -, h₁⟩ := hn.size_le
  have hit (i k : ℕ) : (fun k => k / 2)^[i] k = k / 2 ^ i := by
    induction i generalizing k with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply, ih, pow_succ', Nat.div_div_eq_div_mul]
  have := iterate (h := fun _ k => k / 2) (by fun_prop) hi hn hb fun x i hi => by
      have h₁ := h₁ x
      rw [hit, size_nat]
      rw [size_nat] at h₁
      exact (Nat.succ_le_succ (Nat.div_le_self _ _)).trans h₁
  have h : Feasible fun x => decide ((fun k => k / 2)^[i x] (n x) % 2 = 1) := by fun_prop
  exact h.of_eq fun x => by rw [hit, Nat.testBit_eq_decide_div_mod_eq]

/-- The number of bits needed to write the numbers below `n`. -/
@[fun_prop]
theorem clog {n : Memory × α → ℕ} (hn : Feasible n) : Feasible fun x => Nat.clog 2 (n x) := by
  obtain ⟨b, hb, -, h₁⟩ := hn.size_le
  let H (y : ℕ × ℕ) : ℕ × ℕ := if 2 ≤ y.1 then ((y.1 + 1) / 2, y.2 + 1) else y
  have hit (i : ℕ) (y : ℕ × ℕ) : (H^[i] y).1 ≤ y.1 ∧ (H^[i] y).2 ≤ y.2 + i ∧
      Nat.clog 2 (H^[i] y).1 + (H^[i] y).2 = Nat.clog 2 y.1 + y.2 ∧
        ((H^[i] y).1 < 2 ∨ (H^[i] y).1 + i ≤ y.1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize H^[i] y = z at ih
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
      by_cases hz : 2 ≤ z.1
      · simp only [H, hz, ite_true]
        have h₅ := Nat.clog_of_two_le (b := 2) one_lt_two hz
        rw [show z.1 + 2 - 1 = z.1 + 1 by omega] at h₅
        refine ⟨by omega, by omega, by omega, ?_⟩
        omega
      · simp only [H, hz, ite_false]
        exact ⟨h₁, by omega, h₃, .inl (by omega)⟩
  have := iterate (h := fun _ => H) (by simp only [H]; fun_prop) hn (hn.pair (const 0))
    (b := fun l => 2 * b l + b l + 1) ((((Poly.const 2).mul hb).add hb).add (.const 1))
    fun x i hi => by
      have := h₁ x
      obtain ⟨h₁, h₃, -, -⟩ := hit i (n x, 0)
      rw [size_prod', size_nat, size_nat]
      rw [size_nat] at this
      omega
  refine this.snd.of_eq fun x => ?_
  obtain ⟨-, -, h₂, h₃⟩ := hit (n x) (n x, 0)
  have h₄ : (H^[n x] (n x, 0)).1 < 2 := by
    rcases h₃ with h | h
    · exact h
    · have : (H^[n x] (n x, 0)).1 + n x ≤ n x := h
      omega
  rw [Nat.clog_of_right_le_one (by omega)] at h₂
  simpa using h₂

/-! ### Bounds as feasible numbers -/

/-- The size of a value is a feasible number. -/
@[fun_prop]
theorem size {f : Memory × α → β} (hf : Feasible f) : Feasible fun x => size (f x) := by
  obtain ⟨b, hb, -, h₁⟩ := hf.size_le
  have hit (i k : ℕ) : (fun k => k + 1)^[i] k = k + i := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ih]; omega
  have := iterateSize (h := fun _ k => k + 1) (by fun_prop) hf (const 0) (hb.add (.const 1))
    fun x i hi => by
      have := h₁ x
      rw [hit]
      simp only [size_nat] at *
      omega
  exact this.of_eq fun x => by rw [hit, zero_add]

@[fun_prop]
theorem powConst {n : Memory × α → ℕ} (hn : Feasible n) (k : ℕ) : Feasible fun x => n x ^ k := by
  induction k with
  | zero => exact (const 1).of_eq fun x => (pow_zero _).symm
  | succ k ih => exact (ih.mul hn).of_eq fun x => (pow_succ _ _).symm

/-- The values of a feasible function have sizes below a feasible number. -/
theorem exists_bound {f : Memory × α → β} (hf : Feasible f) : ∃ B : ℕ → ℕ, Monotone B ∧
    (∀ x, Machine.size (f x) ≤ B (Machine.size x.2)) ∧
      ∀ {δ : Type} [Coded δ] {n : Memory × δ → ℕ}, Feasible n → Feasible fun x => B (n x) := by
  obtain ⟨b, ⟨k, hk⟩, -, h⟩ := hf.size_le
  exact ⟨fun n => (n + 2) ^ k, fun m n hmn => Nat.pow_le_pow_left (by omega) k,
    fun x => (h x).trans (hk _), fun hn => by fun_prop⟩

/-- A feasible bound is polynomial. -/
theorem poly_bound {B : Memory × α → ℕ} (hB : Feasible B) :
    ∃ b, Poly b ∧ ∀ x, B x ≤ b (Machine.size x.2) := by
  obtain ⟨b, hb, -, h⟩ := hB.size_le
  exact ⟨b, hb, fun x => by have := h x; rw [size_nat] at this; omega⟩

/-! ### Lists -/

end Feasible

theorem _root_.List.foldr_and_eq_all {ι : Type*} (p : ι → Bool) (l : List ι) :
    l.foldr (fun a c => p a && c) true = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.all_cons]

theorem _root_.List.foldr_or_eq_any {ι : Type*} (p : ι → Bool) (l : List ι) :
    l.foldr (fun a c => p a || c) false = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.any_cons]

/-- A list is empty or has a head and a tail. -/
def uncons : List α → Option (α × List α)
  | [] => none
  | a :: l => some (a, l)

omit [Coded α] in
@[simp] theorem uncons_nil : uncons ([] : List α) = none := rfl

omit [Coded α] in
@[simp] theorem uncons_cons (a : α) (l : List α) : uncons (a :: l) = some (a, l) := rfl

theorem size_append (l l' : List α) : size (l ++ l') + 1 = size l + size l' := by
  induction l with
  | nil => simp only [List.nil_append, size_nil]; omega
  | cons a l ih => simp only [List.cons_append, size_cons]; omega

theorem size_reverse (l : List α) : size l.reverse = size l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := size_append l.reverse [a]
    simp at this ⊢
    omega

theorem one_le_size (l : List α) : 1 ≤ size l := by cases l <;> simp

theorem size_le_of_sublist {l l' : List α} (h : l.Sublist l') : size l ≤ size l' := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp; omega
  | cons_cons a _ ih => simp; omega

theorem size_zip_le (l : List α) (l' : List β) : size (l.zip l') ≤ 2 * size l + size l' := by
  induction l generalizing l' with
  | nil => simp; omega
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      have := ih l'
      simp only [List.zip_cons_cons, size_cons, size_prod]
      omega

theorem size_flatten_le (L : List (List α)) : size L.flatten ≤ size L := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have := size_append l L.flatten
    simp only [List.flatten_cons, size_cons]
    omega

namespace Feasible

@[fun_prop]
theorem uncons {l : Memory × α → List β} (hl : Feasible l) : Feasible fun x => uncons (l x) :=
  hl.recode fun x => by cases l x <;> rfl

@[fun_prop]
theorem cons {a : Memory × α → β} {l : Memory × α → List β} (ha : Feasible a) (hl : Feasible l) :
    Feasible fun x => a x :: l x := by
  have h : Feasible fun x => Option.some (a x, l x) := by fun_prop
  exact h.recode fun _ => rfl

@[fun_prop]
theorem tail {l : Memory × α → List β} (hl : Feasible l) : Feasible fun x => (l x).tail := by
  have h : Feasible fun x => (Machine.uncons (l x)).elim [] fun p => p.2 := by fun_prop
  exact h.of_eq fun x => by cases l x <;> rfl

@[fun_prop]
theorem head? {l : Memory × α → List β} (hl : Feasible l) : Feasible fun x => (l x).head? := by
  have h : Feasible fun x => (Machine.uncons (l x)).map fun p => p.1 := by fun_prop
  exact h.of_eq fun x => by cases l x <;> rfl

@[fun_prop]
theorem headD {l : Memory × α → List β} {d : Memory × α → β} (hl : Feasible l)
    (hd : Feasible d) : Feasible fun x => (l x).headD (d x) := by
  have h : Feasible fun x => (l x).head?.getD (d x) := by fun_prop
  exact h.of_eq fun x => by cases l x <;> rfl

/-- **Loops over a list**, if the intermediate results stay polynomial. -/
theorem foldl_of_poly {h : Memory × α → γ → β → γ} {l : Memory × α → List β} {s : Memory × α → γ}
    (hh : Feasible fun y : Memory × (α × (γ × β)) => h (y.1, y.2.1) y.2.2.1 y.2.2.2)
    (hl : Feasible l) (hs : Feasible s) {b : ℕ → ℕ} (hb : Poly b)
    (hsize : ∀ x, ∀ v, v <+: l x → Machine.size (v.foldl (h x) (s x)) ≤ b (Machine.size x.2)) :
    Feasible fun x => (l x).foldl (h x) (s x) := by
  let H (x : Memory × α) (y : List β × γ) : List β × γ :=
    (Machine.uncons y.1).elim y fun p => (p.2, h x y.2 p.1)
  have hH : Feasible fun y : Memory × (α × (List β × γ)) => H (y.1, y.2.1) y.2.2 := by
    have h₁ : Feasible fun z : Memory × ((α × (List β × γ)) × (β × List β)) =>
        h (z.1, z.2.1.1) z.2.1.2.2 z.2.2.1 :=
      hh.comp (f := fun z : Memory × ((α × (List β × γ)) × (β × List β)) =>
        (z.2.1.1, (z.2.1.2.2, z.2.2.1))) (by fun_prop)
    exact optionElim (by fun_prop) (by fun_prop) (arg.snd.snd.pair h₁)
  have hiter (x : Memory × α) (i : ℕ) (l : List β) (s : γ) :
      (H x)^[i] (l, s) = (l.drop i, (l.take i).foldl (h x) s) := by
    induction i generalizing l s with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      cases l with
      | nil =>
        change (H x)^[i] ([], s) = _
        simpa using ih [] s
      | cons a l => exact ih l (h x s a)
  obtain ⟨m, hm, -, hlm⟩ := hl.size_le
  have := iterateSize hH hl (hl.pair hs) (b := fun n => 2 * m n + b n + 1)
    ((((Poly.const 2).mul hm).add hb).add (.const 1)) fun x i _ => by
      have h₁ := hsize x _ (List.take_prefix i (l x))
      have h₂ := hlm x
      have h₃ := size_le_of_sublist (List.drop_sublist i (l x))
      rw [hiter, size_prod]
      omega
  refine this.snd.of_eq fun x => ?_
  rw [hiter, List.take_of_length_le (length_le_size _)]

/-- A loop over a list, with a feasible bound on the intermediate results. -/
theorem foldl {h : Memory × α → γ → β → γ} {l : Memory × α → List β} {s : Memory × α → γ}
    (hh : Feasible fun y : Memory × (α × (γ × β)) => h (y.1, y.2.1) y.2.2.1 y.2.2.2)
    (hl : Feasible l) (hs : Feasible s) (B : Memory × α → ℕ) (hB : Feasible B)
    (hsize : ∀ x, ∀ v, v <+: l x → Machine.size (v.foldl (h x) (s x)) ≤ B x) :
    Feasible fun x => (l x).foldl (h x) (s x) := by
  obtain ⟨b, hb, h⟩ := hB.poly_bound
  exact foldl_of_poly hh hl hs hb fun x v hv => (hsize x v hv).trans (h x)

@[fun_prop]
theorem reverse {l : Memory × α → List β} (hl : Feasible l) : Feasible fun x => (l x).reverse := by
  have h (l acc : List β) : l.foldl (fun c a => a :: c) acc = l.reverse ++ acc := by
    induction l generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine (foldl (h := fun _ c a => a :: c) (by fun_prop) hl (const []) (fun x => Machine.size (l x))
    (by fun_prop) fun x v hv => ?_).of_eq fun x => by rw [h, List.append_nil]
  rw [h, List.append_nil, size_reverse]
  exact size_le_of_sublist hv.sublist

theorem foldr {h : Memory × α → β → γ → γ} {l : Memory × α → List β} {s : Memory × α → γ}
    (hh : Feasible fun y : Memory × (α × (β × γ)) => h (y.1, y.2.1) y.2.2.1 y.2.2.2)
    (hl : Feasible l) (hs : Feasible s) (B : Memory × α → ℕ) (hB : Feasible B)
    (hsize : ∀ x, ∀ v, v <:+ l x → Machine.size (v.foldr (h x) (s x)) ≤ B x) :
    Feasible fun x => (l x).foldr (h x) (s x) := by
  have hh' : Feasible fun y : Memory × (α × (γ × β)) => h (y.1, y.2.1) y.2.2.2 y.2.2.1 :=
    hh.comp (f := fun y : Memory × (α × (γ × β)) => (y.2.1, (y.2.2.2, y.2.2.1))) (by fun_prop)
  refine (foldl (h := fun x c a => h x a c) hh' hl.reverse hs B hB fun x v hv => ?_).of_eq
    fun x => List.foldl_reverse
  have := hsize x v.reverse (List.reverse_prefix.mp (by rwa [List.reverse_reverse]))
  rwa [List.foldr_reverse] at this

@[fun_prop]
theorem map {f : Memory × α → β → γ} {l : Memory × α → List β}
    (hf : Feasible fun y : Memory × (α × β) => f (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).map (f x) := by
  obtain ⟨B, hB, h₁, h₂⟩ := hf.exists_bound
  have hf' : Feasible fun y : Memory × (α × (β × List γ)) => f (y.1, y.2.1) y.2.2.1 :=
    hf.comp (f := fun y : Memory × (α × (β × List γ)) => (y.2.1, y.2.2.1)) (by fun_prop)
  have h (f : β → γ) (l : List β) : l.foldr (fun a c => f a :: c) [] = l.map f := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  let C (x : Memory × α) : ℕ := B (2 * Machine.size x.2 + Machine.size (l x) + 1)
  have hC : Feasible C := h₂ (by fun_prop)
  refine (foldr (h := fun x a c => f x a :: c) (hf'.cons (by fun_prop)) hl (const [])
    (fun x => Machine.size (l x) * (2 * C x + 2) + 1) (by fun_prop) fun x v hv => ?_).of_eq
    fun x => h _ _
  rw [h]
  refine (size_list_le (m := C x) fun c hc => ?_).trans ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    refine (h₁ (x.1, (x.2, a))).trans (hB ?_)
    have := size_le_of_mem (hv.subset ha)
    rw [size_prod]
    omega
  · rw [List.length_map]
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (hv.length_le.trans (length_le_size _)))

@[fun_prop]
theorem length {l : Memory × α → List β} (hl : Feasible l) : Feasible fun x => (l x).length := by
  have h (l : List β) : l.foldr (fun _ c => c + 1) 0 = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine (foldr (h := fun _ _ c => c + 1) (by fun_prop) hl (const 0)
    (fun x => Machine.size (l x) + 1) (by fun_prop) fun x v hv => ?_).of_eq fun x => h _
  rw [h, size_nat]
  exact Nat.succ_le_succ (hv.length_le.trans (length_le_size _))

@[fun_prop]
theorem append {l l' : Memory × α → List β} (hl : Feasible l) (hl' : Feasible l') :
    Feasible fun x => l x ++ l' x := by
  have h (l l' : List β) : l.foldr (fun a c => a :: c) l' = l ++ l' := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine (foldr (h := fun _ a c => a :: c) (by fun_prop) hl hl'
    (fun x => Machine.size (l x) + Machine.size (l' x)) (by fun_prop) fun x v hv => ?_).of_eq
    fun x => h _ _
  rw [h]
  have := size_append v (l' x)
  have := size_le_of_sublist hv.sublist
  omega

@[fun_prop]
theorem flatten {l : Memory × α → List (List β)} (hl : Feasible l) :
    Feasible fun x => (l x).flatten := by
  have h (l : List (List β)) : l.foldr (fun a c => a ++ c) [] = l.flatten := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine (foldr (h := fun _ a c => a ++ c) (by fun_prop) hl (const [])
    (fun x => Machine.size (l x)) (by fun_prop) fun x v hv => ?_).of_eq fun x => h _
  rw [h]
  exact (size_flatten_le v).trans (size_le_of_sublist hv.sublist)

@[fun_prop]
theorem flatMap {f : Memory × α → β → List γ} {l : Memory × α → List β}
    (hf : Feasible fun y : Memory × (α × β) => f (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).flatMap (f x) :=
  (map hf hl).flatten.of_eq fun _ => rfl

@[fun_prop]
theorem filter {p : Memory × α → β → Bool} {l : Memory × α → List β}
    (hp : Feasible fun y : Memory × (α × β) => p (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).filter (p x) := by
  have h (p : β → Bool) (l : List β) :
      l.foldr (fun a c => bif p a then a :: c else c) [] = l.filter p := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, ih, List.filter_cons]; cases p a <;> rfl
  have hp' : Feasible fun y : Memory × (α × (β × List β)) => p (y.1, y.2.1) y.2.2.1 :=
    hp.comp (f := fun y : Memory × (α × (β × List β)) => (y.2.1, y.2.2.1)) (by fun_prop)
  refine (foldr (h := fun x a c => bif p x a then a :: c else c)
    (hp'.cond (by fun_prop) (by fun_prop)) hl (const [])
    (fun x => Machine.size (l x)) (by fun_prop) fun x v hv => ?_).of_eq fun x => h _ _
  rw [h]
  exact size_le_of_sublist (List.filter_sublist.trans hv.sublist)

@[fun_prop]
theorem all {p : Memory × α → β → Bool} {l : Memory × α → List β}
    (hp : Feasible fun y : Memory × (α × β) => p (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).all (p x) := by
  have hp' : Feasible fun y : Memory × (α × (β × Bool)) => p (y.1, y.2.1) y.2.2.1 :=
    hp.comp (f := fun y : Memory × (α × (β × Bool)) => (y.2.1, y.2.2.1)) (by fun_prop)
  exact (foldr (h := fun x a c => p x a && c) (hp'.and (by fun_prop)) hl (const true)
    (fun _ => 1) (by fun_prop) fun x v hv => le_rfl).of_eq fun x => List.foldr_and_eq_all _ _

@[fun_prop]
theorem any {p : Memory × α → β → Bool} {l : Memory × α → List β}
    (hp : Feasible fun y : Memory × (α × β) => p (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).any (p x) := by
  have hp' : Feasible fun y : Memory × (α × (β × Bool)) => p (y.1, y.2.1) y.2.2.1 :=
    hp.comp (f := fun y : Memory × (α × (β × Bool)) => (y.2.1, y.2.2.1)) (by fun_prop)
  exact (foldr (h := fun x a c => p x a || c) (hp'.or (by fun_prop)) hl (const false)
    (fun _ => 1) (by fun_prop) fun x v hv => le_rfl).of_eq fun x => List.foldr_or_eq_any _ _

@[fun_prop]
theorem find? {p : Memory × α → β → Bool} {l : Memory × α → List β}
    (hp : Feasible fun y : Memory × (α × β) => p (y.1, y.2.1) y.2.2) (hl : Feasible l) :
    Feasible fun x => (l x).find? (p x) := by
  have h : Feasible fun x => ((l x).filter (p x)).head? := (filter hp hl).head?
  exact h.of_eq fun x => List.head?_filter

@[fun_prop]
theorem foldXor {l : Memory × α → List Bool} (hl : Feasible l) :
    Feasible fun x => (l x).foldr Bool.xor false :=
  foldr (h := fun _ a c => Bool.xor a c) (by fun_prop) hl (const false)
    (fun _ => 1) (by fun_prop) fun x v hv => le_rfl

@[fun_prop]
theorem sum {l : Memory × α → List ℕ} (hl : Feasible l) : Feasible fun x => (l x).sum := by
  have h (l : List ℕ) : Machine.size l.sum ≤ Machine.size l := by
    induction l with
    | nil => simp
    | cons a l ih => simp at ih ⊢; omega
  refine (foldr (h := fun _ a c => a + c) (by fun_prop) hl (const 0)
    (fun x => Machine.size (l x)) (by fun_prop) fun x v hv => ?_).of_eq fun x => ?_
  · exact (h v).trans (size_le_of_sublist hv.sublist)
  · exact List.sum_eq_foldr.symm

@[fun_prop]
theorem range {n : Memory × α → ℕ} (hn : Feasible n) : Feasible fun x => List.range (n x) := by
  have h (i : ℕ) : (fun l : List ℕ => l.length :: l)^[i] [] = (List.range i).reverse := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]; simp [List.range_succ]
  obtain ⟨b, hb, hB⟩ := (show Feasible fun x => n x * (2 * n x + 2) + 1 by fun_prop).poly_bound
  have := iterate (h := fun _ (l : List ℕ) => l.length :: l) (by fun_prop) hn (const []) hb
    fun x i hi => by
      refine le_trans ?_ (hB x)
      rw [h, size_reverse]
      refine (size_list_le (m := n x) fun a ha => ?_).trans (Nat.succ_le_succ ?_)
      · have := List.mem_range.mp ha
        rw [size_nat]
        omega
      · rw [List.length_range]
        exact Nat.mul_le_mul_right _ hi
  exact this.reverse.of_eq fun x => by rw [h, List.reverse_reverse]

@[fun_prop]
theorem drop {l : Memory × α → List β} {n : Memory × α → ℕ} (hl : Feasible l) (hn : Feasible n) :
    Feasible fun x => (l x).drop (n x) := by
  have h (i : ℕ) (l : List β) : List.tail^[i] l = l.drop i := by
    induction i generalizing l with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, ih]; cases l <;> simp
  obtain ⟨b, hb, -, h₁⟩ := hl.size_le
  exact (iterate (h := fun _ => List.tail) (by fun_prop) hn hl hb fun x i _ => by
    rw [h]
    exact (size_le_of_sublist (List.drop_sublist _ _)).trans (h₁ x)).of_eq fun x => h _ _

@[fun_prop]
theorem getElem? {l : Memory × α → List β} {n : Memory × α → ℕ} (hl : Feasible l)
    (hn : Feasible n) : Feasible fun x => (l x)[n x]? := by
  have h : Feasible fun x => ((l x).drop (n x)).head? := by fun_prop
  exact h.of_eq fun x => List.head?_drop

@[fun_prop]
theorem getD {l : Memory × α → List β} {n : Memory × α → ℕ} {d : Memory × α → β}
    (hl : Feasible l) (hn : Feasible n) (hd : Feasible d) :
    Feasible fun x => (l x).getD (n x) (d x) := by
  have h : Feasible fun x => ((l x)[n x]?).getD (d x) := by fun_prop
  exact h.of_eq fun x => by rw [List.getD_eq_getElem?_getD]

@[fun_prop]
theorem zip {l : Memory × α → List β} {l' : Memory × α → List γ} (hl : Feasible l)
    (hl' : Feasible l') : Feasible fun x => (l x).zip (l' x) := by
  let H (y : List γ × List (β × γ)) (a : β) : List γ × List (β × γ) :=
    (Machine.uncons y.1).elim y fun p => (p.2, (a, p.1) :: y.2)
  have hH (v : List β) (l' : List γ) (acc : List (β × γ)) :
      v.foldl H (l', acc) = (l'.drop v.length, (v.zip l').reverse ++ acc) := by
    induction v generalizing l' acc with
    | nil => simp
    | cons a v ih =>
      cases l' with
      | nil => exact (ih [] acc).trans (by simp)
      | cons b l' => exact (ih l' ((a, b) :: acc)).trans (by simp)
  have := foldl (h := fun _ => H) (by simp only [H]; fun_prop) hl (hl'.pair (const []))
    (fun x => 2 * Machine.size (l' x) + (2 * Machine.size (l x) + Machine.size (l' x)) + 1)
    (by fun_prop) fun x v hv => by
      rw [hH, List.append_nil, size_prod, size_reverse]
      have h₁ := size_zip_le v (l' x)
      have h₂ := size_le_of_sublist hv.sublist
      have h₃ := size_le_of_sublist (List.drop_sublist v.length (l' x))
      omega
  exact this.snd.reverse.of_eq fun x => by rw [hH]; simp

@[fun_prop]
theorem zipWith {f : Memory × α → β → γ → δ} {l : Memory × α → List β} {l' : Memory × α → List γ}
    (hf : Feasible fun y : Memory × (α × (β × γ)) => f (y.1, y.2.1) y.2.2.1 y.2.2.2)
    (hl : Feasible l) (hl' : Feasible l') : Feasible fun x => (l x).zipWith (f x) (l' x) := by
  have h : Feasible fun x => ((l x).zip (l' x)).map fun p => f x p.1 p.2 := map hf (hl.zip hl')
  exact h.of_eq fun x => List.map_zip_eq_zipWith

@[fun_prop]
theorem take {l : Memory × α → List β} {n : Memory × α → ℕ} (hl : Feasible l) (hn : Feasible n) :
    Feasible fun x => (l x).take (n x) := by
  have h : Feasible fun x => ((l x).zip (List.range (n x))).map fun p => p.1 := by fun_prop
  refine h.of_eq fun x => ?_
  refine List.ext_getElem (by simp [min_comm]) fun i h₁ h₂ => ?_
  simp

@[fun_prop]
theorem replicate {n : Memory × α → ℕ} {a : Memory × α → β} (hn : Feasible n) (ha : Feasible a) :
    Feasible fun x => List.replicate (n x) (a x) := by
  have ha' : Feasible fun y : Memory × (α × ℕ) => a (y.1, y.2.1) := ha.comp arg.fst
  exact (map (f := fun x _ => a x) ha' hn.range).of_eq fun x => by
    rw [List.map_const', List.length_range]

/-! ### Words and equality -/

/-- The bits of a raw word. -/
@[fun_prop]
theorem word {w : Memory × α → Raw} (hw : Feasible w) : Feasible fun x => (w x).word := by
  have h (l acc : List Bool) : l.foldl (fun c a => a :: c) acc = l.reverse ++ acc := by
    induction l generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih]
  obtain ⟨b, hb, -, h₁⟩ := hw.size_le
  have := foldBits (h := fun y : Memory × (Bool × List Bool) => y.2.1 :: y.2.2) (by fun_prop) hw
    (const []) (b := fun n => 4 * b n + 1) (((Poly.const 4).mul hb).add (.const 1)) fun x v hv => by
      have h₂ := h₁ x
      have h₃ := hv.length_le
      rw [h, List.append_nil, size_bits, List.length_reverse]
      change (w x).word.length ≤ _ at h₂
      omega
  exact this.reverse.of_eq fun x => by rw [h]; simp

/-- A word of bits as a raw word. -/
@[fun_prop]
theorem raw {w : Memory × α → List Bool} (hw : Feasible w) : Feasible fun x => Raw.mk (w x) := by
  have h (l : List Bool) : l.foldr (fun a c => Raw.mk (a :: c.word)) ⟨[]⟩ = ⟨l⟩ := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine (foldr (h := fun _ a c => Raw.mk (a :: c.word))
    (rawCons (by fun_prop) (by fun_prop)) hw (const ⟨[]⟩) (fun x => Machine.size (w x))
    (by fun_prop) fun x v hv => ?_).of_eq fun x => h _
  rw [h, size_raw, size_bits]
  have := hv.length_le
  omega

/-- Equality is decided by comparing codes. -/
@[fun_prop]
theorem decide_eq {f g : Memory × α → β} [∀ x, Decidable (f x = g x)] (hf : Feasible f)
    (hg : Feasible g) : Feasible fun x => decide (f x = g x) := by
  have hf' : Feasible fun x => (Raw.mk (enc (f x))).word := hf.toRaw.word
  have hg' : Feasible fun x => (Raw.mk (enc (g x))).word := hg.toRaw.word
  have h : Feasible fun x => decide ((Raw.mk (enc (f x))).word.length =
      (Raw.mk (enc (g x))).word.length) &&
        ((Raw.mk (enc (f x))).word.zip (Raw.mk (enc (g x))).word).all
          fun p => !Bool.xor p.1 p.2 := by fun_prop
  refine h.of_eq fun x => ?_
  have hw (u v : List Bool) :
      (decide (u.length = v.length) && (u.zip v).all fun p => !Bool.xor p.1 p.2) = true ↔
        u = v := by
    induction u generalizing v with
    | nil => cases v <;> simp
    | cons a u ih =>
      cases v with
      | nil => simp
      | cons b v =>
        have := ih v
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        cases a <;> cases b <;> simp [← this]
  rw [Bool.eq_iff_iff, hw, decide_eq_true_eq]
  exact Coded.enc_injective.eq_iff

@[fun_prop]
theorem beq [BEq β] [LawfulBEq β] {f g : Memory × α → β} (hf : Feasible f) (hg : Feasible g) :
    Feasible fun x => f x == g x := by
  classical
  have h : Feasible fun x => decide (f x = g x) := by fun_prop
  exact h.of_eq fun x => by rw [Bool.eq_iff_iff]; simp

end Feasible

end TrulyConcurrentDebate.Machine
