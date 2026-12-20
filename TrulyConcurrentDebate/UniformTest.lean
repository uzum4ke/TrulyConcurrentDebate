module

public import TrulyConcurrentDebate.CitedPCPP
public import TrulyConcurrentDebate.Proximity

/-!
# Proposition 5.3 with its running times

`UniformTest` is the test of Proposition 5.3 for all inputs at once, with the three clauses on
polynomial time. "A proof `P` computable in polynomial time from `K, W` passes on every tape" and
"the addresses and the acceptance predicate can be computed in polynomial time from `K, ρ` alone".

The statement is for any polynomial-time relation, not only for `K(W) = 1`. The test is used for the
relation that `W` is a valid table for a public circuit, and that relation is decided directly.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine

/-! ### Removing adaptivity -/

/-- All words of fewer than `Q` bits, the states of the "constant-size answer tree". -/
def strings (Q : ℕ) : List (List Bool) := (List.range Q).flatMap BitField.words

theorem mem_strings {Q : ℕ} {a : List Bool} : a ∈ strings Q ↔ a.length < Q := by
  simp [strings, BitField.mem_words]

theorem one_le_length_strings (Q : ℕ) : 1 ≤ (strings (Q + 1)).length :=
  List.length_pos_of_mem (a := []) (mem_strings.mpr (by simp))

/-- The verdict of an oracle machine, with the answer in each state given in advance. -/
def follow (next : List Bool → ℕ ⊕ Bool) (answer : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, a => (next a).elim (fun _ => false) id
  | n + 1, a => (next a).elim (fun _ => follow next answer n (a ++ [answer a])) id

theorem follow_eq_verdict {next : List Bool → ℕ ⊕ Bool} {answer : List Bool → Bool}
    {oracle : ℕ → Bool} {Q : ℕ}
    (h : ∀ a i, a.length < Q → next a = .inl i → answer a = oracle i) {n : ℕ} {a : List Bool}
    (hn : a.length + n ≤ Q) : follow next answer n a = verdict next oracle n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [follow, verdict]
    cases hi : next a with
    | inl i =>
      rw [Sum.elim_inl, Sum.elim_inl, h a i (by omega) hi]
      exact ih (by simp; omega)
    | inr b => rfl

/-- The verdict depends on the oracle at the positions that can be queried. -/
theorem verdict_congr {next : List Bool → ℕ ⊕ Bool} {oracle oracle' : ℕ → Bool} {Q : ℕ}
    (h : ∀ a i, a.length < Q → next a = .inl i → oracle i = oracle' i) {n : ℕ} {a : List Bool}
    (hn : a.length + n ≤ Q) : verdict next oracle n a = verdict next oracle' n a := by
  let answer (a : List Bool) : Bool := Sum.elim oracle (fun _ => false) (next a)
  rw [← follow_eq_verdict (answer := answer) (fun a i _ hi => by simp only [answer, hi]; rfl) hn]
  exact follow_eq_verdict (fun a i ha hi => by simp only [answer, hi]; exact h a i ha hi) hn

/-- The answer in state `a`, from the answers in all states in their order. -/
def answerIn (Q : ℕ) (w a : List Bool) : Bool :=
  ((((strings Q).zip w).find? fun p => p.1 == a).map fun p => p.2).getD false

theorem find?_zip_eq {l : List (List Bool)} {w : List Bool} (f : List Bool → Bool)
    (h : ∀ j (hj : j < l.length), w[j]? = some (f l[j])) {a : List Bool} (ha : a ∈ l) :
    ((l.zip w).find? fun p => p.1 == a) = some (a, f a) := by
  induction l generalizing w with
  | nil => simp at ha
  | cons b l ih =>
    have h₀ := h 0 (by simp)
    cases w with
    | nil => simp at h₀
    | cons c w =>
      obtain rfl : c = f b := by simpa using h₀
      rw [List.zip_cons_cons, List.find?_cons]
      by_cases hb : b = a
      · subst hb
        simp
      · have : (b == a) = false := by simpa using hb
        simp only [this]
        refine ih (fun j hj => ?_) ((List.mem_cons.mp ha).resolve_left fun h => hb h.symm)
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [List.getElem?_cons_succ, List.getElem_cons_succ] at this

theorem answerIn_eq {Q : ℕ} {w : List Bool} (f : List Bool → Bool)
    (h : ∀ j (hj : j < (strings Q).length), w[j]? = some (f (strings Q)[j])) {a : List Bool}
    (ha : a.length < Q) : answerIn Q w a = f a := by
  rw [answerIn, find?_zip_eq f h (mem_strings.mpr ha)]
  rfl

/-- The part of a tape for the `i`-th repetition. -/
def chunk (r i : ℕ) (ρ : List Bool) : List Bool := (ρ.drop (r * i)).take r

theorem chunk_list {t r : ℕ} (ρ : Word (t * r)) (i : Fin t) :
    chunk r i ρ.list = Word.list fun j : Fin r => ρ (finProdFinEquiv (i, j)) := by
  have h : r * i + r ≤ t * r := by
    have : r * (i.val + 1) ≤ r * t := Nat.mul_le_mul_left r i.isLt
    rw [mul_comm t r]
    linarith
  refine List.ext_getElem ?_ fun j h₁ h₂ => ?_
  · simp only [chunk, List.length_take, List.length_drop, Word.length_list]
    omega
  · simp only [chunk, Word.list, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    refine congrArg ρ (Fin.ext ?_)
    simp only [finProdFinEquiv_apply_val]
    omega

/-! ### The uniform test -/

/-- The test of **Proposition 5.3** for the words `W` of `n x` bits with `R x W`, uniformly in the
explicit input `x`. The positions of the word are followed by those of the proof. -/
structure UniformTest (X : Type) [Coded X] (n : X → ℕ) (R : X → List Bool → Bool) (δ : ℝ) (q : ℕ)
    where
  /-- The constant in the bounds. -/
  width : ℕ
  /-- The number of bits of a tape. -/
  tape : X → ℕ
  /-- The last address of the proof. -/
  last : X → ℕ
  /-- The canonical proof. -/
  canonical : X × List Bool → List Bool
  /-- The position of a probe. -/
  position : X × (List Bool × ℕ) → ℕ
  /-- The acceptance predicate. -/
  accept : X × (List Bool × List Bool) → Bool
  polyTime_tape : PolyTime tape
  /-- "A proof `P` computable in polynomial time from `K, W`". -/
  polyTime_canonical : PolyTime canonical
  /-- "The addresses … can be computed in polynomial time from `K, ρ` alone." -/
  polyTime_position : PolyTime position
  /-- "The acceptance predicate can be computed in polynomial time from `K, ρ` alone." -/
  polyTime_accept : PolyTime accept
  /-- "A uniform tape `ρ` of `O_δ(log(M+2))` bits." -/
  tape_le : ∀ x, tape x ≤ width * Nat.clog 2 (size x + 2)
  /-- "Addresses of length `O_δ(log(M+2))`." -/
  last_le : ∀ x, last x + 1 ≤ (size x + 2) ^ width
  length_canonical : ∀ x y, R x y = true → (canonical (x, y)).length = last x + 1
  position_lt : ∀ x (ρ : Word (tape x)) k, k < q → position (x, (ρ.list, k)) < n x + (last x + 1)
  complete : ∀ x y, R x y = true → ∀ ρ : Word (tape x),
    accept (x, (ρ.list, (List.range q).map fun k =>
      (y ++ canonical (x, y)).getD (position (x, (ρ.list, k))) false)) = true
  sound : ∀ x (y : Word (n x)), (∀ y' : Word (n x), R x y'.list = true → δ < relDist y y') →
    ∀ P : Word (last x + 1), 1 / 2 ≤ Pr (uniform (Word (tape x)))
      {ρ | accept (x, (ρ.list, (List.range q).map fun k =>
        (y.list ++ P.list).getD (position (x, (ρ.list, k))) false)) = false}

section Existence

variable {X : Type} [Coded X] (V : X × (List Bool × List Bool) → ℕ ⊕ Bool) (r : X → ℕ) (Q t : ℕ)

/-- The `k`-th probe. Probes are numbered by repetitions and states, where states of `Q` answers
are included so that there is at least one. An ignored probe goes to the first position. -/
def probePosition (z : X × (List Bool × ℕ)) : ℕ :=
  if ((strings (Q + 1)).getD (z.2.2 % (strings (Q + 1)).length) []).length < Q then
    Sum.elim id (fun _ => 0) (V (z.1, (chunk (r z.1) (z.2.2 / (strings (Q + 1)).length) z.2.1,
      (strings (Q + 1)).getD (z.2.2 % (strings (Q + 1)).length) [])))
  else 0

/-- "Repeat independently a constant number of times, requiring all tests to pass." -/
def probeAccept (z : X × (List Bool × List Bool)) : Bool :=
  (List.range t).all fun i => follow (fun a => V (z.1, (chunk (r z.1) i z.2.1, a)))
    (answerIn (Q + 1) (z.2.2.drop ((strings (Q + 1)).length * i))) Q []

variable {V r Q t}

theorem polyTime_probePosition (hV : PolyTime V) (hr : PolyTime r) :
    PolyTime (probePosition V r Q) := by
  generalize hS : strings (Q + 1) = S
  have h₁ : Feasible fun z : Memory × (X × (List Bool × ℕ)) => r z.2.1 := hr.call (by fun_prop)
  have h₂ : Feasible fun z : Memory × (X × (List Bool × ℕ)) =>
      V (z.2.1, (chunk (r z.2.1) (z.2.2.2 / S.length) z.2.2.1,
        S.getD (z.2.2.2 % S.length) [])) := by
    refine hV.call (Feasible.arg.fst.pair (Feasible.pair ?_ (by fun_prop)))
    exact (Feasible.drop (by fun_prop) (h₁.mul (by fun_prop))).take h₁
  have h₃ := Feasible.sumElim (σ := Unit) (f := fun x => x.2.2) (g := fun _ => 0) (by fun_prop)
    (by fun_prop) (.const ()) h₂
  have h₄ := Feasible.ite (p := fun z : Memory × (X × (List Bool × ℕ)) =>
    (S.getD (z.2.2.2 % S.length) []).length < Q) (by fun_prop) h₃ (.const 0)
  subst hS
  exact h₄.polyTime

/-- The input of one repetition. -/
abbrev Repetition (X : Type) := Memory × ((X × (List Bool × List Bool)) × ℕ)

theorem polyTime_probeAccept (hV : PolyTime V) (hr : PolyTime r) :
    PolyTime (probeAccept V r Q t) := by
  have hr' : Feasible fun y : Repetition X => r y.2.1.1 := hr.call (by fun_prop)
  have hchunk : Feasible fun y : Repetition X => chunk (r y.2.1.1) y.2.2 y.2.1.2.1 :=
    (Feasible.drop (by fun_prop) (hr'.mul (by fun_prop))).take hr'
  have hanswer {a : Repetition X → List Bool} (ha : Feasible a) : Feasible fun y =>
      answerIn (Q + 1) (y.2.1.2.2.drop ((strings (Q + 1)).length * y.2.2)) (a y) := by
    have h : Feasible fun y : Repetition X => ((strings (Q + 1)).zip
      (y.2.1.2.2.drop ((strings (Q + 1)).length * y.2.2))).find? fun p => p.1 == a y :=
        Feasible.find? (p := fun (y : Repetition X) (p : List Bool × Bool) => p.1 == a y)
          (Feasible.beq (by fun_prop) (ha.comp Feasible.arg.fst)) (by fun_prop)
    unfold answerIn
    exact (h.optionMap (g := fun (_ : Repetition X) (p : List Bool × Bool) => p.2)
      (by fun_prop)).optionGetD (.const false)
  have hquery {a : Repetition X → List Bool} (ha : Feasible a) : Feasible fun y =>
      V (y.2.1.1, (chunk (r y.2.1.1) y.2.2 y.2.1.2.1, a y)) :=
    hV.call ((show Feasible fun y : Repetition X => y.2.1.1 by fun_prop).pair (hchunk.pair ha))
  have hfollow (n : ℕ) : ∀ {a : Repetition X → List Bool}, Feasible a → Feasible fun y =>
      follow (fun a => V (y.2.1.1, (chunk (r y.2.1.1) y.2.2 y.2.1.2.1, a)))
        (answerIn (Q + 1) (y.2.1.2.2.drop ((strings (Q + 1)).length * y.2.2))) n (a y) := by
    induction n with
    | zero =>
      intro a ha
      exact Feasible.sumElim (σ := Unit) (f := fun _ => false) (g := fun x => x.2.2) (by fun_prop)
        (by fun_prop) (.const ()) (hquery ha)
    | succ n ih =>
      intro a ha
      exact Feasible.sumElim (f := fun x => x.2.1) (g := fun x => x.2.2) (by fun_prop)
        (by fun_prop) (ih (ha.append ((hanswer ha).cons (.const [])))) (hquery ha)
  exact (Feasible.all (p := fun (y : Memory × (X × (List Bool × List Bool))) i =>
    follow (fun a => V (y.2.1, (chunk (r y.2.1) i y.2.2.1, a)))
      (answerIn (Q + 1) (y.2.2.2.drop ((strings (Q + 1)).length * i))) Q [])
    (hfollow Q (.const [])) (.const (List.range t))).polyTime

omit [Coded X] in
/-- The predicate reads the answers of the oracle machine in all repetitions. -/
theorem probeAccept_eq {x : X} {ρ : List Bool} {z : ℕ → Bool} : probeAccept V r Q t (x, (ρ,
    (List.range (t * (strings (Q + 1)).length)).map fun k =>
      z (probePosition V r Q (x, (ρ, k))))) =
      (List.range t).all fun i =>
        verdict (fun a => V (x, (chunk (r x) i ρ, a))) z Q [] := by
  rw [probeAccept, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun i hi => ?_
  rw [List.mem_range] at hi
  refine iff_of_eq (congrArg (· = true) (follow_eq_verdict (Q := Q) (fun a j ha hj => ?_)
    (by simp)))
  refine (answerIn_eq (fun a => z (if a.length < Q then
    Sum.elim id (fun _ => 0) (V (x, (chunk (r x) i ρ, a))) else 0)) (fun k hk => ?_)
      (Nat.lt_succ_of_lt ha)).trans ?_
  · have hlt : (strings (Q + 1)).length * i + k < t * (strings (Q + 1)).length := by
      have : (strings (Q + 1)).length * (i + 1) ≤ (strings (Q + 1)).length * t :=
        Nat.mul_le_mul_left _ hi
      rw [mul_comm t]
      linarith
    dsimp only
    rw [List.getElem?_drop, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
      probePosition]
    dsimp only
    rw [Nat.mul_add_div (one_le_length_strings Q), Nat.div_eq_of_lt hk,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk, add_zero, List.getD_eq_getElem _ _ hk]
  · dsimp only at hj
    rw [ite_eq_left ha, hj]
    rfl

theorem getD_append_singleton {l : List Bool} {b : Bool} {i : ℕ} (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := List.getD_append _ _ _ _ h

end Existence

/-- **Proposition 5.3** with its clauses on polynomial time, from the cited theorem. The relation
`R` is decided in polynomial time, and its words have length `n x`. -/
theorem exists_uniformTest (hPCPP : StrongCanonicalPCPP) {X : Type} [Coded X]
    {R : X → List Bool → Bool} {n : X → ℕ} (hR : PolyTime fun x : X × List Bool => R x.1 x.2)
    (hn : PolyTime n) (hlen : ∀ x y, R x y = true → y.length = n x) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4) : ∃ q, 1 ≤ q ∧ Nonempty (UniformTest X n R δ q) := by
  classical
  obtain ⟨α, Q, c, p, canonical, V, hα, hcan, hV, hp, hplen, hrange, hcomplete, hsound⟩ :=
    hPCPP.coded hR hn hlen
  let β := min (α * δ) 1
  have hβ : 0 < β := lt_min (by positivity) one_pos
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - β < 1 by linarith)
  have ht₁ : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · norm_num at ht
    · exact h
  let r (x : X) : ℕ := c * Nat.clog 2 (size x + 2)
  have hr : PolyTime r :=
    Feasible.polyTime (f := r) (show Feasible fun x : Memory × X =>
      c * Nat.clog 2 (size x.2 + 2) by fun_prop)
  have hS := one_le_length_strings Q
  -- "List every probe on the constant-size answer tree."
  have hV' (x : X) (ρ : Word (t * r x)) (i : ℕ) (hi : i < t) : ∃ ρ' : Word (r x),
      chunk (r x) i ρ.list = ρ'.list := ⟨_, chunk_list ρ ⟨i, hi⟩⟩
  refine ⟨t * (strings (Q + 1)).length, Nat.mul_pos ht₁ hS, ⟨{
    width := t * c + c + 1
    tape := fun x => t * r x
    last := p
    canonical := fun x => canonical x ++ [false]
    position := probePosition V r Q
    accept := probeAccept V r Q t
    polyTime_tape := ?_
    polyTime_canonical := ((hcan.call Feasible.arg).append (.const [false])).polyTime
    polyTime_position := polyTime_probePosition hV hr
    polyTime_accept := polyTime_probeAccept hV hr
    tape_le := fun x => ?_
    last_le := fun x => ?_
    length_canonical := fun x y hy => ?_
    position_lt := fun x ρ k hk => ?_
    complete := fun x y hy ρ => ?_
    sound := fun x y hfar P => ?_ }⟩⟩
  · exact ((Feasible.const t).mul (hr.call Feasible.arg)).polyTime
  · calc t * (c * Nat.clog 2 (size x + 2)) = t * c * Nat.clog 2 (size x + 2) :=
          (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h₁ : 1 ≤ (size x + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have h₂ := hp x
    calc p x + 1 ≤ (size x + 2) ^ c * (size x + 2) := by nlinarith
      _ = (size x + 2) ^ (c + 1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · rw [List.length_append, hplen x y hy]
    rfl
  · have hi : k / (strings (Q + 1)).length < t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    obtain ⟨ρ', hρ'⟩ := hV' x ρ _ hi
    rw [probePosition]
    dsimp only
    split
    · next hlen =>
      rw [hρ']
      cases hv : V (x, (ρ'.list, (strings (Q + 1)).getD (k % (strings (Q + 1)).length) [])) with
      | inl i =>
        have := hrange x ρ' _ i hlen hv
        change i < _
        omega
      | inr b => exact Nat.add_pos_right _ (Nat.succ_pos _)
    · exact Nat.add_pos_right _ (Nat.succ_pos _)
  · rw [probeAccept_eq (z := fun i => (y ++ (canonical (x, y) ++ [false])).getD i false),
      List.all_eq_true]
    intro i hi
    obtain ⟨ρ', hρ'⟩ := hV' x ρ i (List.mem_range.mp hi)
    rw [hρ', ← hcomplete x y hy ρ']
    refine verdict_congr (Q := Q) (fun a j ha hj => ?_) (by simp)
    rw [← List.append_assoc]
    refine getD_append_singleton ?_
    rw [List.length_append, hlen x y hy, hplen x y hy]
    exact hrange x ρ' a j ha hj
  · let P' : Word (p x) := fun a => P a.castSucc
    have hP : P.list = P'.list ++ [P (Fin.last _)] := by
      rw [Word.list, Word.list, List.ofFn_succ_last]
    have hbase : β ≤ Pr (uniform (Word (r x))) {ρ | verdict (fun a => V (x, (ρ.list, a)))
        (fun i => (y.list ++ P'.list).getD i false) Q [] = false} := by
      refine (min_le_left _ _).trans (hsound x y P' δ (by linarith) fun y' _ hy' _ => ?_)
      exact (hfar y' hy').le.trans (le_max_left _ _)
    refine le_trans ?_ ((one_sub_pow_le_Pr (t := t) _ hbase).trans
      (Pr_mono _ fun ρ hρ => ?_))
    · linarith
    · obtain ⟨i, hi⟩ := hρ
      rw [Set.mem_ofPred_eq, probeAccept_eq (z := fun i => (y.list ++ P.list).getD i false),
        ← Bool.not_eq_true, List.all_eq_true]
      intro hcontra
      have h₁ := hcontra i (List.mem_range.mpr i.isLt)
      rw [chunk_list ρ i] at h₁
      refine Bool.false_ne_true (Eq.trans (Eq.symm hi) (Eq.trans ?_ h₁))
      refine verdict_congr (Q := Q) (fun a j ha hj => ?_) (by simp)
      rw [hP, ← List.append_assoc]
      refine (getD_append_singleton ?_).symm
      rw [List.length_append, Word.length_list, Word.length_list]
      exact hrange x _ a j ha hj

namespace UniformTest

variable {X : Type} [Coded X] {n : X → ℕ} {R : X → List Bool → Bool} {δ : ℝ} {q : ℕ}
  (U : UniformTest X n R δ q)

theorem getD_append_list {a b : ℕ} (y : Word a) (P : Word b) (f : Fin a ⊕ Fin b) :
    (y.list ++ P.list).getD (f.elim Fin.val fun d => a + d) false = f.elim y P := by
  cases f with
  | inl i =>
    change (y.list ++ P.list).getD i false = y i
    rw [List.getD_append _ _ _ _ (by simp), Word.getD_list]
  | inr i =>
    change (y.list ++ P.list).getD (a + i) false = P i
    rw [List.getD_append_right _ _ _ _ (by simp), Word.length_list,
      Nat.add_sub_cancel_left, Word.getD_list]

/-- The probe on tape `ρ` as a position of the word or an address of the proof. -/
def probe (x : X) (ρ : Word (U.tape x)) (k : Fin q) : Fin (n x) ⊕ Fin (U.last x + 1) :=
  if h : U.position (x, (ρ.list, k)) < n x then .inl ⟨_, h⟩
  else .inr ⟨U.position (x, (ρ.list, k)) - n x, by
    have := U.position_lt x ρ k k.isLt
    omega⟩

theorem position_probe (x : X) (ρ : Word (U.tape x)) (k : Fin q) :
    (U.probe x ρ k).elim Fin.val (fun d => n x + d) = U.position (x, (ρ.list, k)) := by
  rw [probe]
  split
  · rfl
  · change n x + (_ - n x) = _
    omega

theorem answers_probe (x : X) (y : Word (n x)) (P : Word (U.last x + 1)) (ρ : Word (U.tape x)) :
    (Word.list fun k => Sum.elim y P (U.probe x ρ k)) = (List.range q).map fun k =>
      (y.list ++ P.list).getD (U.position (x, (ρ.list, k))) false := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  refine (List.getElem_ofFn (f := fun k => Sum.elim y P (U.probe x ρ k)) h₁).trans ?_
  have := position_probe U x ρ ⟨k, by simpa using h₁⟩
  rw [← this]
  exact (getD_append_list y P _).symm

/-- The canonical proof as a word. -/
def proof (x : X) (W : Word (n x)) : Word (U.last x + 1) := fun a =>
  (U.canonical (x, W.list)).getD a false

theorem list_proof {x : X} {W : Word (n x)} (hW : R x W.list = true) :
    (U.proof x W).list = U.canonical (x, W.list) := by
  have hlen := U.length_canonical x _ hW
  refine List.ext_getElem (by rw [Word.length_list, hlen]) fun i h₁ h₂ => ?_
  exact (List.getElem_ofFn (f := U.proof x W) h₁).trans (List.getD_eq_getElem _ _ h₂)

/-- The test of Proposition 5.3 for one explicit input. -/
def test (x : X) : ProximityTest (Fin (n x)) (fun W => R x (Word.list W) = true) δ q where
  tape := U.tape x
  last := U.last x
  probe := U.probe x
  accept ρ w := U.accept (x, (ρ.list, w.list))
  canonical := U.proof x
  complete W hW ρ := by
    rw [answers_probe, list_proof U hW]
    exact U.complete x _ hW ρ
  sound W hW P := by
    refine (U.sound x W hW P).trans_eq (congrArg (Pr _) (Set.ext fun ρ => ?_))
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, answers_probe]

end UniformTest

end TrulyConcurrentDebate
