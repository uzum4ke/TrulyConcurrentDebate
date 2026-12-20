module

public import TrulyConcurrentDebate.Arithmetic

/-!
# The size of circuits

Lemma 5.2 and Theorems 6.4 and 7.2 are about polynomial-size circuits. A circuit is built here one
gate at a time, as a list of the functions computed at its nodes. Circuits of logarithmic depth have
polynomial size, and one circuit can be fed with the outputs of others.
-/

@[expose] public section

namespace TrulyConcurrentDebate

variable {N : ℕ}

/-! ### Adding a node -/

namespace Circuit

/-- The same nodes and one more, which becomes the output. -/
def snoc (C : Circuit N) (n : Node N C.size) : Circuit N where
  size := C.size + 1
  node v := if h : v.val < C.size then C.node ⟨v, h⟩ else
    cast (congrArg (Node N) (by omega : C.size = v.val)) n
  output := Fin.last C.size

/-- The value of a node from the values of the earlier ones. -/
def _root_.TrulyConcurrentDebate.Node.eval {v : ℕ} (val : Fin v → Bool) (z : Word N) :
    Node N v → Bool
  | .lit j b => z j == b
  | .const b => b
  | .and a b => val a && val b
  | .or a b => val a || val b

theorem evalAt_eq (C : Circuit N) (z : Word N) (v : Fin C.size) :
    C.evalAt z v = (C.node v).eval (fun a => C.evalAt z ⟨a, a.isLt.trans v.isLt⟩) z := by
  rw [evalAt]
  cases C.node v <;> rfl

theorem evalAt_snoc_of_lt (C : Circuit N) (n : Node N C.size) (z : Word N) (v : ℕ)
    (h : v < C.size) : (C.snoc n).evalAt z ⟨v, h.trans (Nat.lt_succ_self _)⟩ =
      C.evalAt z ⟨v, h⟩ := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rw [evalAt_eq, evalAt_eq C]
    have hnode : (C.snoc n).node ⟨v, h.trans (Nat.lt_succ_self _)⟩ = C.node ⟨v, h⟩ :=
      dite_eq_left h
    rw [hnode]
    refine congrArg (fun val => (C.node ⟨v, h⟩).eval val z) (funext fun a => ?_)
    exact ih a.val a.isLt (a.isLt.trans h)

theorem eval_snoc (C : Circuit N) (n : Node N C.size) (z : Word N) :
    (C.snoc n).eval z = n.eval (C.evalAt z) z := by
  rw [eval, evalAt_eq]
  have hnode : (C.snoc n).node (Fin.last C.size) = n := by
    simp only [snoc, Fin.val_last, lt_irrefl, dite_false, cast_eq]
  change ((C.snoc n).node (Fin.last C.size)).eval _ z = _
  rw [hnode]
  refine congrArg (fun val => n.eval val z) (funext fun a => ?_)
  exact C.evalAt_snoc_of_lt n z a a.isLt

end Circuit

/-! ### Programs -/

/-- The functions computed at the nodes of a circuit, the latest first. Each is a literal, a
constant or a gate on two earlier ones. -/
inductive Program : List (Word N → Bool) → Prop
  | nil : Program []
  | lit {L} (hL : Program L) (j : Fin N) (b : Bool) : Program ((fun z => z j == b) :: L)
  | const {L} (hL : Program L) (b : Bool) : Program ((fun _ => b) :: L)
  | and {L f g} (hL : Program L) (hf : f ∈ L) (hg : g ∈ L) :
      Program ((fun z => f z && g z) :: L)
  | or {L f g} (hL : Program L) (hf : f ∈ L) (hg : g ∈ L) :
      Program ((fun z => f z || g z) :: L)

namespace Program

theorem exists_nodes {L : List (Word N → Bool)} (hL : Program L) : L = [] ∨
    ∃ C : Circuit N, C.size = L.length ∧ C.eval = L.headD (fun _ => false) ∧
      ∀ f ∈ L, ∃ v : Fin C.size, ∀ z, C.evalAt z v = f z := by
  have step {L : List (Word N → Bool)} {f : Word N → Bool} (C : Circuit N)
      (hsize : C.size = L.length) (hC : ∀ g ∈ L, ∃ v : Fin C.size, ∀ z, C.evalAt z v = g z)
      (n : Node N C.size) (hn : ∀ z, n.eval (C.evalAt z) z = f z) :
      ∃ C : Circuit N, C.size = (f :: L).length ∧ C.eval = (f :: L).headD (fun _ => false) ∧
        ∀ g ∈ f :: L, ∃ v : Fin C.size, ∀ z, C.evalAt z v = g z := by
    have heval : (C.snoc n).eval = f := funext fun z => (C.eval_snoc n z).trans (hn z)
    refine ⟨C.snoc n, congrArg (· + 1) hsize, heval, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨(C.snoc n).output, fun z => congrFun heval z⟩
    · obtain ⟨v, hv⟩ := hC g hg
      exact ⟨⟨v, v.isLt.trans (Nat.lt_succ_self _)⟩, fun z =>
        (C.evalAt_snoc_of_lt n z v v.isLt).trans (hv z)⟩
  have start (n : Node N 0) (f : Word N → Bool) (hn : ∀ val z, n.eval val z = f z) :
      ∃ C : Circuit N, C.size = [f].length ∧ C.eval = [f].headD (fun _ => false) ∧
        ∀ g ∈ [f], ∃ v : Fin C.size, ∀ z, C.evalAt z v = g z := by
    let C : Circuit N := ⟨1, fun v => cast (congrArg (Node N) (by omega : 0 = v.val)) n, 0⟩
    have h (z : Word N) : C.evalAt z 0 = f z := by
      rw [Circuit.evalAt_eq]
      exact hn _ z
    refine ⟨C, rfl, funext h, fun g hg => ?_⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨0, h⟩
  induction hL with
  | nil => exact .inl rfl
  | lit hL j b ih =>
    right
    rcases ih with rfl | ⟨C, hsize, -, hC⟩
    · exact start (.lit j b) _ fun _ _ => rfl
    · exact step C hsize hC (.lit j b) fun _ => rfl
  | const hL b ih =>
    right
    rcases ih with rfl | ⟨C, hsize, -, hC⟩
    · exact start (.const b) _ fun _ _ => rfl
    · exact step C hsize hC (.const b) fun _ => rfl
  | and hL hf hg ih =>
    right
    rcases ih with rfl | ⟨C, hsize, -, hC⟩
    · exact absurd hf List.not_mem_nil
    · obtain ⟨v, hv⟩ := hC _ hf
      obtain ⟨w, hw⟩ := hC _ hg
      exact step C hsize hC (.and v w) fun z => congrArg₂ (· && ·) (hv z) (hw z)
  | or hL hf hg ih =>
    right
    rcases ih with rfl | ⟨C, hsize, -, hC⟩
    · exact absurd hf List.not_mem_nil
    · obtain ⟨v, hv⟩ := hC _ hf
      obtain ⟨w, hw⟩ := hC _ hg
      exact step C hsize hC (.or v w) fun z => congrArg₂ (· || ·) (hv z) (hw z)

/-- The program whose last line is `f` is a circuit for `f` with one node for each line. -/
theorem exists_circuit {L : List (Word N → Bool)} {f : Word N → Bool} (hL : Program (f :: L)) :
    ∃ C : Circuit N, C.size = L.length + 1 ∧ C.eval = f := by
  rcases hL.exists_nodes with h | ⟨C, hsize, heval, -⟩
  · cases h
  · exact ⟨C, hsize, heval⟩

/-- A formula of depth `d` adds at most `2^(d+1) − 1` lines. -/
theorem exists_formula {L : List (Word N → Bool)} (hL : Program L) (φ : Formula N) :
    ∃ L', Program L' ∧ L ⊆ L' ∧ L'.length + 1 ≤ L.length + 2 ^ (φ.depth + 1) ∧ φ.eval ∈ L' := by
  induction φ generalizing L with
  | lit j b => exact ⟨_, hL.lit j b, List.subset_cons_self _ _, by simp [Formula.depth],
      List.mem_cons_self⟩
  | const b => exact ⟨_, hL.const b, List.subset_cons_self _ _, by simp [Formula.depth],
      List.mem_cons_self⟩
  | and φ ψ h₁ h₂ =>
    obtain ⟨L₁, hL₁, hs₁, hl₁, hm₁⟩ := h₁ hL
    obtain ⟨L₂, hL₂, hs₂, hl₂, hm₂⟩ := h₂ hL₁
    refine ⟨_, hL₂.and (hs₂ hm₁) hm₂, (hs₁.trans hs₂).trans (List.subset_cons_self _ _), ?_,
      List.mem_cons_self⟩
    have h₃ : 2 ^ (φ.depth + 1) ≤ 2 ^ (max φ.depth ψ.depth + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have h₄ : 2 ^ (ψ.depth + 1) ≤ 2 ^ (max φ.depth ψ.depth + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    rw [Formula.depth, List.length_cons, pow_succ 2 (max φ.depth ψ.depth + 1)]
    omega
  | or φ ψ h₁ h₂ =>
    obtain ⟨L₁, hL₁, hs₁, hl₁, hm₁⟩ := h₁ hL
    obtain ⟨L₂, hL₂, hs₂, hl₂, hm₂⟩ := h₂ hL₁
    refine ⟨_, hL₂.or (hs₂ hm₁) hm₂, (hs₁.trans hs₂).trans (List.subset_cons_self _ _), ?_,
      List.mem_cons_self⟩
    have h₃ : 2 ^ (φ.depth + 1) ≤ 2 ^ (max φ.depth ψ.depth + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have h₄ : 2 ^ (ψ.depth + 1) ≤ 2 ^ (max φ.depth ψ.depth + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    rw [Formula.depth, List.length_cons, pow_succ 2 (max φ.depth ψ.depth + 1)]
    omega

/-- A function of depth `d` adds at most `2^(d+1)` lines. -/
theorem exists_depth {L : List (Word N → Bool)} (hL : Program L) {d : ℕ} {g : Word N → Bool}
    (hg : HasDepth d g) :
    ∃ L', Program L' ∧ L ⊆ L' ∧ L'.length ≤ L.length + 2 ^ (d + 1) ∧ g ∈ L' := by
  obtain ⟨φ, hφ, h⟩ := hg
  obtain ⟨L', hL', hs, hl, hm⟩ := hL.exists_formula φ
  have : 2 ^ (φ.depth + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨L', hL', hs, by omega, ?_⟩
  rwa [show g = φ.eval from (funext h).symm]

/-- Several functions of depth `d`, each with its complement. -/
theorem exists_family {L : List (Word N → Bool)} (hL : Program L) {d : ℕ} : (n : ℕ) →
    (g : Fin n → Word N → Bool) → (∀ j, HasDepth d (g j)) →
      ∃ L', Program L' ∧ L ⊆ L' ∧ L'.length ≤ L.length + n * (2 * 2 ^ (d + 1)) ∧
        ∀ j, g j ∈ L' ∧ (fun z => !g j z) ∈ L'
  | 0, _, _ => ⟨L, hL, List.Subset.refl _, by simp, fun j => j.elim0⟩
  | n + 1, g, hg => by
    obtain ⟨L₁, hL₁, hs₁, hl₁, hm₁⟩ := exists_family hL n (fun j => g j.castSucc)
      fun j => hg _
    obtain ⟨L₂, hL₂, hs₂, hl₂, hm₂⟩ := hL₁.exists_depth (hg (Fin.last n))
    obtain ⟨L₃, hL₃, hs₃, hl₃, hm₃⟩ := hL₂.exists_depth (hg (Fin.last n)).not
    refine ⟨L₃, hL₃, (hs₁.trans hs₂).trans hs₃, ?_, fun j => ?_⟩
    · rw [Nat.succ_mul]
      omega
    · refine Fin.lastCases ⟨hs₃ hm₂, hm₃⟩ (fun j => ?_) j
      exact ⟨hs₃ (hs₂ (hm₁ j).1), hs₃ (hs₂ (hm₁ j).2)⟩

/-- One copy of a circuit, and one of its dual, fed with functions that are already available. -/
theorem exists_comp {L : List (Word N → Bool)} (hL : Program L) {n : ℕ} (C : Circuit n)
    (x : Word N → Word n) (hx : ∀ j, (fun z => x z j) ∈ L ∧ (fun z => !x z j) ∈ L) :
    ∃ L', Program L' ∧ L ⊆ L' ∧ L'.length ≤ L.length + 2 * C.size ∧
      (fun z => C.eval (x z)) ∈ L' ∧ (fun z => !C.eval (x z)) ∈ L' := by
  have key (k : ℕ) (hk : k ≤ C.size) : ∃ L', Program L' ∧ L ⊆ L' ∧
      L'.length ≤ L.length + 2 * k ∧ ∀ v : Fin C.size, v.val < k →
        (fun z => C.evalAt (x z) v) ∈ L' ∧ (fun z => !C.evalAt (x z) v) ∈ L' := by
    induction k with
    | zero => exact ⟨L, hL, List.Subset.refl _, le_rfl, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨L₁, hL₁, hs₁, hl₁, hm₁⟩ := ih (by omega)
      have add (f g : Word N → Bool) (L₂ : List (Word N → Bool)) (hL₂ : Program (f :: g :: L₁))
          (hf : ∀ z, C.evalAt (x z) ⟨k, hk⟩ = f z) (hg : ∀ z, (!C.evalAt (x z) ⟨k, hk⟩) = g z) :
          ∃ L', Program L' ∧ L ⊆ L' ∧ L'.length ≤ L.length + 2 * (k + 1) ∧
            ∀ v : Fin C.size, v.val < k + 1 →
              (fun z => C.evalAt (x z) v) ∈ L' ∧ (fun z => !C.evalAt (x z) v) ∈ L' := by
        refine ⟨_, hL₂, fun h hh => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs₁ hh)),
          by simp only [List.length_cons]; omega, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hm₁ v hv).1),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hm₁ v hv).2)⟩
        · obtain rfl : v = ⟨k, hk⟩ := Fin.ext hv
          rw [funext hf, funext hg]
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      have hval (z : Word N) := C.evalAt_eq (x z) ⟨k, hk⟩
      cases hnode : C.node ⟨k, hk⟩ with
      | lit j b =>
        simp only [hnode, Node.eval] at hval
        have h₁ := hs₁ (hx j).1
        have h₂ := hs₁ (hx j).2
        cases b
        · refine add _ _ [] ((hL₁.and h₁ h₁).and (List.mem_cons_of_mem _ h₂)
            (List.mem_cons_of_mem _ h₂)) (fun z => ?_) fun z => ?_ <;>
              rw [hval z] <;> cases x z j <;> rfl
        · refine add _ _ [] ((hL₁.and h₂ h₂).and (List.mem_cons_of_mem _ h₁)
            (List.mem_cons_of_mem _ h₁)) (fun z => ?_) fun z => ?_ <;>
              rw [hval z] <;> cases x z j <;> rfl
      | const b =>
        simp only [hnode, Node.eval] at hval
        exact add _ _ [] ((hL₁.const !b).const b) hval fun z => by rw [hval z]
      | and a b =>
        simp only [hnode, Node.eval] at hval
        have ha := hm₁ ⟨a, a.isLt.trans hk⟩ a.isLt
        have hb := hm₁ ⟨b, b.isLt.trans hk⟩ b.isLt
        exact add _ _ [] ((hL₁.or ha.2 hb.2).and (List.mem_cons_of_mem _ ha.1)
          (List.mem_cons_of_mem _ hb.1)) hval fun z => by rw [hval z, Bool.not_and]
      | or a b =>
        simp only [hnode, Node.eval] at hval
        have ha := hm₁ ⟨a, a.isLt.trans hk⟩ a.isLt
        have hb := hm₁ ⟨b, b.isLt.trans hk⟩ b.isLt
        exact add _ _ [] ((hL₁.and ha.2 hb.2).or (List.mem_cons_of_mem _ ha.1)
          (List.mem_cons_of_mem _ hb.1)) hval fun z => by rw [hval z, Bool.not_or]
  obtain ⟨L', hL', hs, hl, hm⟩ := key C.size le_rfl
  exact ⟨L', hL', hs, hl, hm C.output C.output.isLt⟩

end Program

/-- A function of depth `d` has a circuit with at most `2^(d+1) + 1` nodes. -/
theorem HasDepth.exists_circuit {d : ℕ} {g : Word N → Bool} (hg : HasDepth d g) :
    ∃ C : Circuit N, C.size ≤ 2 ^ (d + 1) + 1 ∧ C.eval = g := by
  obtain ⟨L, hL, -, hl, hm⟩ := Program.nil.exists_depth hg
  obtain ⟨C, hC, h⟩ := (hL.and hm hm).exists_circuit
  exact ⟨C, by rw [hC]; simpa using hl, h.trans (funext fun z => Bool.and_self _)⟩

end TrulyConcurrentDebate
