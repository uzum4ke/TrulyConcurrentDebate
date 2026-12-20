module

public import TrulyConcurrentDebate.Machine.Simulate
public import TrulyConcurrentDebate.Machine.Field
public import TrulyConcurrentDebate.Table

/-!
# The cited theorem on proofs of proximity, with running times

Proposition 5.3 rests on a theorem of Paradise about every NP relation. `StrongCanonicalPCPP` states
it for relations on words, with the running times that Propositions 5.3 and 7.3 use. It is not an
axiom, and no result of the paper assumes it: the part that Proposition 5.3 uses is proved as
`PCPP.exists_pcpp` in `UniformPCPP`. The statement is kept to compare that part with the source.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine

/-! ### Oracle machines with few queries -/

/-- The verdict of an oracle machine with at most `n` more queries. After the answers `a` so far,
`next a` is the position of the next query or the verdict. -/
def verdict (next : List Bool → ℕ ⊕ Bool) (oracle : ℕ → Bool) : ℕ → List Bool → Bool
  | 0, a => (next a).elim (fun _ => false) id
  | n + 1, a => (next a).elim (fun i => verdict next oracle n (a ++ [oracle i])) id

/-- The bits of a word as a list. -/
def Word.list {n : ℕ} (w : Word n) : List Bool := List.ofFn w

@[simp] theorem Word.length_list {n : ℕ} (w : Word n) : w.list.length = n := List.length_ofFn

theorem Word.list_injective {n : ℕ} : Function.Injective (Word.list (n := n)) :=
  List.ofFn_injective

theorem Word.exists_list {n : ℕ} (l : List Bool) (h : l.length = n) : ∃ w : Word n, w.list = l := by
  subst h
  exact ⟨l.get, List.ofFn_get l⟩

theorem Word.getD_list {n : ℕ} (w : Word n) (i : Fin n) (d : Bool) : w.list.getD i d = w i := by
  rw [Word.list, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- Paradise, *Smooth and strong PCPs*, Definition 1.9 and Theorem 1.12. "Every NP-relation has a
smooth and strong canonical PCPP with logarithmic randomness complexity and constant query
complexities."

An NP relation is given by a polynomial-time decision `R` of pairs `(x, y)`. The witnesses of `x`
have length `n x`, which is computed in polynomial time, so relative distances between them make
sense. The theorem gives a "probabilistic polynomial-time oracle machine" and "a polynomial-time
computable canonical proof strategy". The machine is `V`. From the explicit input, the tape and the
answers so far it computes its next query, a position in `y` followed by the proof, or its verdict.

*Canonical completeness*: the canonical proof of a witness passes on every tape. *Strong canonical
soundness*: a word and a proof are rejected with probability at least `α` times the least value,
over witnesses `y'`, of the larger of the distances to `y'` and to its canonical proof, and with
probability at least `α` if there is no witness. Both cases are covered by the bound `μ ≤ 1`. The
theorem also gives smoothness, which is not recorded here. -/
def StrongCanonicalPCPP : Prop :=
  ∀ (R : List Bool → List Bool → Bool) (n : List Bool → ℕ),
    PolyTime (fun x : List Bool × List Bool => R x.1 x.2) → PolyTime n →
    (∀ x y, R x y = true → y.length = n x) →
    ∃ (α : ℝ) (Q c : ℕ) (p : List Bool → ℕ) (canonical : List Bool × List Bool → List Bool)
      (V : List Bool × (List Bool × List Bool) → ℕ ⊕ Bool),
      0 < α ∧ PolyTime canonical ∧ PolyTime V ∧
      (∀ x, p x ≤ (x.length + 2) ^ c) ∧
      (∀ x y, R x y = true → (canonical (x, y)).length = p x) ∧
      (∀ x (ρ : Word (c * Nat.clog 2 (x.length + 2))) (a : List Bool) (i : ℕ), a.length < Q →
        V (x, (ρ.list, a)) = .inl i → i < n x + p x) ∧
      (∀ x y, R x y = true → ∀ ρ : Word (c * Nat.clog 2 (x.length + 2)),
        verdict (fun a => V (x, (ρ.list, a))) (fun i => (y ++ canonical (x, y)).getD i false) Q [] =
          true) ∧
      ∀ x (y : Word (n x)) (P : Word (p x)) (μ : ℝ), μ ≤ 1 →
        (∀ (y' : Word (n x)) (P' : Word (p x)), R x y'.list = true →
          P'.list = canonical (x, y'.list) → μ ≤ max (relDist y y') (relDist P P')) →
        α * μ ≤ Pr (uniform (Word (c * Nat.clog 2 (x.length + 2))))
          {ρ | verdict (fun a => V (x, (ρ.list, a)))
            (fun i => (y.list ++ P.list).getD i false) Q [] = false}

/-! ### Structured inputs -/

/-- The bits of the code of a value. -/
def codeWord {X : Type} [Coded X] (x : X) : List Bool := (Raw.mk (enc x)).word

theorem length_codeWord {X : Type} [Coded X] (x : X) : (codeWord x).length = size x := rfl

@[fun_prop]
theorem Machine.Feasible.codeWord {α X : Type} [Coded α] [Coded X] {f : Memory × α → X}
    (hf : Feasible f) : Feasible fun x => codeWord (f x) := hf.toRaw.word

/-- A polynomial-time function of coded data extends to all words in place of the codes. -/
theorem exists_extension {X Y β : Type} [Coded X] [Coded Y] [Coded β] {f : X × Y → β}
    (hf : PolyTime f) : ∃ g : List Bool × Y → Raw, PolyTime g ∧
      ∀ x y, (g (codeWord x, y)).word = enc (f (x, y)) := by
  obtain ⟨p, k, hp⟩ := hf
  let input (z : List Bool × Y) : List Bool := pack z.1 (enc z.2)
  have hdouble {α : Type} [Coded α] {w : Memory × α → List Bool} (hw : Feasible w) :
      Feasible fun x => double (w x) := by
    unfold double
    fun_prop
  have hinput : Feasible fun z : Memory × (List Bool × Y) => input z.2 := by
    have h₁ : Feasible fun z : Memory × (List Bool × Y) => double z.2.1 := hdouble (by fun_prop)
    have h₂ : Feasible fun z : Memory × (List Bool × Y) => codeWord z.2.2 := by fun_prop
    exact h₁.append ((Feasible.const false).cons h₂)
  refine ⟨fun z => ⟨Simulate.run p (((input z).length + 2) ^ k) (input z)⟩,
    ((Feasible.simulate p ((hinput.length.add (.const 2)).powConst k) hinput).raw).polyTime,
    fun x y => ?_⟩
  exact Simulate.run_eq (hp _ _ (x, y)) (le_of_eq rfl)

/-- The cited theorem for explicit inputs that are not words, with `size x` in place of their
length. -/
theorem StrongCanonicalPCPP.coded (h : StrongCanonicalPCPP) {X : Type} [Coded X]
    {R : X → List Bool → Bool} {n : X → ℕ} (hR : PolyTime fun x : X × List Bool => R x.1 x.2)
    (hn : PolyTime n) (hlen : ∀ x y, R x y = true → y.length = n x) :
    ∃ (α : ℝ) (Q c : ℕ) (p : X → ℕ) (canonical : X × List Bool → List Bool)
      (V : X × (List Bool × List Bool) → ℕ ⊕ Bool),
      0 < α ∧ PolyTime canonical ∧ PolyTime V ∧
      (∀ x, p x ≤ (size x + 2) ^ c) ∧
      (∀ x y, R x y = true → (canonical (x, y)).length = p x) ∧
      (∀ x (ρ : Word (c * Nat.clog 2 (size x + 2))) (a : List Bool) (i : ℕ), a.length < Q →
        V (x, (ρ.list, a)) = .inl i → i < n x + p x) ∧
      (∀ x y, R x y = true → ∀ ρ : Word (c * Nat.clog 2 (size x + 2)),
        verdict (fun a => V (x, (ρ.list, a))) (fun i => (y ++ canonical (x, y)).getD i false) Q [] =
          true) ∧
      ∀ x (y : Word (n x)) (P : Word (p x)) (μ : ℝ), μ ≤ 1 →
        (∀ (y' : Word (n x)) (P' : Word (p x)), R x y'.list = true →
          P'.list = canonical (x, y'.list) → μ ≤ max (relDist y y') (relDist P P')) →
        α * μ ≤ Pr (uniform (Word (c * Nat.clog 2 (size x + 2))))
          {ρ | verdict (fun a => V (x, (ρ.list, a)))
            (fun i => (y.list ++ P.list).getD i false) Q [] = false} := by
  -- the length of the witnesses as a function of all words
  have hn' : PolyTime fun x : X × Unit => n x.1 := hn.comp (f := Prod.fst)
    (Feasible.polyTime (by fun_prop))
  obtain ⟨g, hg, hg'⟩ := exists_extension hn'
  let n' (w : List Bool) : ℕ := ((g (w, ())).word.filter fun b => b).length
  have hn'' : PolyTime n' := by
    have h₁ : Feasible fun w : Memory × List Bool => g (w.2, ()) := hg.call (by fun_prop)
    exact ((Feasible.filter (p := fun _ b => b) (by fun_prop) h₁.word).length).polyTime
  have hnx (x : X) : n' (codeWord x) = n x := by
    simp only [n', hg' x ()]
    simp [enc]
  -- the relation on all words
  obtain ⟨d, hd, hd'⟩ := exists_extension hR
  let R' (w y : List Bool) : Bool :=
    decide ((d (w, y)).word = [true]) && decide (y.length = n' w)
  have hR' : PolyTime fun x : List Bool × List Bool => R' x.1 x.2 := by
    have h₁ : Feasible fun w : Memory × (List Bool × List Bool) => d (w.2.1, w.2.2) :=
      hd.call (by fun_prop)
    have h₂ : Feasible fun w : Memory × (List Bool × List Bool) => n' w.2.1 :=
      hn''.call (by fun_prop)
    exact ((h₁.word.decide_eq (.const [true])).and
      (Feasible.arg.snd.length.decide_natEq h₂)).polyTime
  have hRx (x : X) (y : List Bool) : R' (codeWord x) y = R x y := by
    have hcode : decide ((d (codeWord x, y)).word = [true]) = R x y := by
      rw [hd' x y]
      cases R x y <;> simp [enc]
    simp only [R', hcode, hnx]
    cases h : R x y
    · rfl
    · simp [hlen x y h]
  obtain ⟨α, Q, c, p, canonical, V, hα, hcan, hV, hp, hplen, hrange, hcomplete, hsound⟩ :=
    h R' n' hR' hn'' fun w y hw => by
      simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.2
  refine ⟨α, Q, c, fun x => p (codeWord x), fun x => canonical (codeWord x.1, x.2),
    fun x => V (codeWord x.1, x.2), hα, ?_, ?_, fun x => hp _, fun x y hy => ?_,
    fun x ρ a i ha hi => ?_, fun x y hy ρ => ?_, fun x y P μ hμ hdist => ?_⟩
  · exact (hcan.call (f := fun x : Memory × (X × List Bool) => (codeWord x.2.1, x.2.2))
      (by fun_prop)).polyTime
  · exact (hV.call (f := fun x : Memory × (X × (List Bool × List Bool)) =>
      (codeWord x.2.1, x.2.2)) (by fun_prop)).polyTime
  · exact hplen _ _ ((hRx x y).trans hy)
  · rw [← hnx]
    exact hrange (codeWord x) ρ a i ha hi
  · exact hcomplete (codeWord x) y ((hRx x y).trans hy) ρ
  · have key := hsound (codeWord x)
    rw [hnx] at key
    refine key y P μ hμ fun y' P' hy' hP' => hdist y' P' ?_ hP'
    rwa [hRx] at hy'

end TrulyConcurrentDebate
