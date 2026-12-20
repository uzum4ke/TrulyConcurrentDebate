module

public import TrulyConcurrentDebate.UniformTest
public import TrulyConcurrentDebate.Circuit

/-!
# The circuit proximity test

Proposition 5.3 for Boolean circuits, with its clauses on polynomial time. A circuit is given to the
machines as the list of its nodes, with addresses in unary. This listing has polynomial length in
the number of input terminals and nodes, so logarithms of the two lengths agree up to a constant.
-/

@[expose] public section

namespace TrulyConcurrentDebate

open Machine

/-! ### Listings of circuits -/

/-- The entry of a node in the listing of a circuit. A literal has its coordinate and sign. A gate
is marked by `true` for AND and has the addresses of its two inputs. -/
abbrev NodeEntry := (ℕ × Bool) ⊕ (Bool ⊕ (Bool × (ℕ × ℕ)))

/-- The entry of a node. -/
def Node.entry {N v : ℕ} : Node N v → NodeEntry
  | .lit j b => .inl (j, b)
  | .const b => .inr (.inl b)
  | .and a b => .inr (.inr (true, (a, b)))
  | .or a b => .inr (.inr (false, (a, b)))

theorem Node.entry_injective {N v : ℕ} : Function.Injective (Node.entry (N := N) (v := v)) := by
  rintro (⟨j, b⟩ | b | ⟨a, b⟩ | ⟨a, b⟩) (⟨j', b'⟩ | b' | ⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp_all [Node.entry, Fin.ext_iff]

/-- The number of input terminals, the list of all nodes, and the address of the output. -/
abbrev Listing := ℕ × (List NodeEntry × ℕ)

namespace Circuit

variable {N : ℕ}

/-- The listing of a circuit. -/
def listing (C : Circuit N) : Listing := (N, (List.ofFn fun v => (C.node v).entry, C.output))

theorem listing_injective : Function.Injective fun C : Σ N, Circuit N => C.2.listing := by
  rintro ⟨N, ⟨s, node, out⟩⟩ ⟨N', ⟨s', node', out'⟩⟩ h
  simp only [listing, Prod.mk.injEq] at h
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain rfl : s = s' := by simpa using congrArg List.length h₁
  obtain rfl : node = node' := by
    funext v
    exact Node.entry_injective (congrFun (List.ofFn_injective h₁) v)
  obtain rfl := Fin.ext h₂
  rfl

instance : Coded (Σ N, Circuit N) :=
  ⟨fun C => enc C.2.listing, fun _ _ h => listing_injective (Coded.enc_injective h)⟩

/-- The value of a node from the values of all earlier ones. -/
def entryValue (z vs : List Bool) (e : NodeEntry) : Bool :=
  e.elim (fun p => z.getD p.1 false == p.2) fun e => e.elim id fun p =>
    bif p.1 then vs.getD p.2.1 false && vs.getD p.2.2 false
    else vs.getD p.2.1 false || vs.getD p.2.2 false

/-- The values of the nodes in their order. -/
def values (z : List Bool) (l : List NodeEntry) : List Bool :=
  l.foldl (fun vs e => vs ++ [entryValue z vs e]) []

/-- Evaluation of a listing. -/
def evalListing (L : Listing) (z : List Bool) : Bool := (values z L.2.1).getD L.2.2 false

theorem length_foldl_values (z : List Bool) (l : List NodeEntry) (vs : List Bool) :
    (l.foldl (fun vs e => vs ++ [entryValue z vs e]) vs).length = vs.length + l.length := by
  induction l generalizing vs with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih]; simp; omega

theorem values_take (C : Circuit N) (z : Word N) {k : ℕ} (hk : k ≤ C.size) :
    values z.list ((List.ofFn fun v => (C.node v).entry).take k) =
      List.ofFn fun v : Fin k => C.evalAt z ⟨v, v.isLt.trans_le hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    have hlen : k < (List.ofFn fun v => (C.node v).entry).length := by simpa using hk
    have hget (a : ℕ) (ha : a < k) :
        (List.ofFn fun v : Fin k => C.evalAt z ⟨v, v.isLt.trans_le (Nat.le_of_succ_le hk)⟩).getD a
          false = C.evalAt z ⟨a, by omega⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
    rw [List.take_succ_eq_append_getElem hlen, values, List.foldl_append]
    rw [values] at ih
    rw [ih, List.foldl_cons, List.foldl_nil, List.ofFn_succ_last, List.getElem_ofFn]
    refine congrArg₂ _ rfl (congrArg (fun b => [b]) ?_)
    change _ = C.evalAt z ⟨k, hk⟩
    rw [evalAt]
    cases h : C.node ⟨k, hk⟩ with
    | lit j b => exact congrArg (· == b) (Word.getD_list z j false)
    | const b => rfl
    | and a b => exact congrArg₂ (· && ·) (hget a a.isLt) (hget b b.isLt)
    | or a b => exact congrArg₂ (· || ·) (hget a a.isLt) (hget b b.isLt)

/-- Evaluation of the listing gives the value of the circuit. -/
theorem evalListing_listing (C : Circuit N) (z : Word N) :
    evalListing C.listing z.list = C.eval z := by
  have h := values_take C z le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [evalListing, listing, h, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

end Circuit

/-! ### Running times -/

section Time

variable {α : Type} [Coded α]

@[fun_prop]
theorem Machine.Feasible.listing {C : Memory × α → Σ N, Circuit N} (hC : Feasible C) :
    Feasible fun x => (C x).2.listing := hC.recode fun _ => rfl

theorem feasible_entryValue : Feasible fun x : Memory × (List Bool × (List Bool × NodeEntry)) =>
    Circuit.entryValue x.2.1 x.2.2.1 x.2.2.2 := by
  have h₁ : Feasible fun y : Memory × (List Bool × (ℕ × Bool)) =>
      y.2.1.getD y.2.2.1 false == y.2.2.2 := by fun_prop
  have h₂ : Feasible fun y : Memory × (List Bool × (Bool × (ℕ × ℕ))) =>
      bif y.2.2.1 then y.2.1.getD y.2.2.2.1 false && y.2.1.getD y.2.2.2.2 false
      else y.2.1.getD y.2.2.2.1 false || y.2.1.getD y.2.2.2.2 false := by fun_prop
  have h₃ : Feasible fun y : Memory × (List Bool × Bool) => y.2.2 := by fun_prop
  have h₄ := Feasible.sumElim h₃ h₂ (e := fun x : Memory × (List Bool × (Bool ⊕
    (Bool × (ℕ × ℕ)))) => x.2.1) (s := fun x => x.2.2) (by fun_prop) (by fun_prop)
  have h₅ := h₁.comp (f := fun y : Memory × ((List Bool × List Bool) × (ℕ × Bool)) =>
    (y.2.1.1, y.2.2)) (by fun_prop)
  have h₆ := h₄.comp (f := fun y : Memory × ((List Bool × List Bool) ×
    (Bool ⊕ (Bool × (ℕ × ℕ)))) => (y.2.1.2, y.2.2)) (by fun_prop)
  exact Feasible.sumElim h₅ h₆ (e := fun x : Memory × (List Bool × (List Bool × NodeEntry)) =>
    (x.2.1, x.2.2.1)) (s := fun x => x.2.2.2) (by fun_prop) (by fun_prop)

/-- Circuit evaluation takes polynomial time. -/
@[fun_prop]
theorem Machine.Feasible.evalListing {L : Memory × α → Listing} {z : Memory × α → List Bool}
    (hL : Feasible L) (hz : Feasible z) : Feasible fun x => Circuit.evalListing (L x) (z x) := by
  have h : Feasible fun x => Circuit.values (z x) (L x).2.1 := by
    unfold Circuit.values
    refine Feasible.foldl (h := fun x vs e => vs ++ [Circuit.entryValue (z x) vs e]) ?_
      (by fun_prop) (.const []) (fun x => 4 * (L x).2.1.length + 1) (by fun_prop) fun x v hv => ?_
    · refine Feasible.append (by fun_prop) (Feasible.cons ?_ (.const []))
      exact feasible_entryValue.comp (f := fun y : Memory × (α × (List Bool × NodeEntry)) =>
        (z (y.1, y.2.1), (y.2.2.1, y.2.2.2))) ((hz.comp Feasible.arg.fst).pair (by fun_prop))
    · rw [size_bits, Circuit.length_foldl_values]
      have := hv.length_le
      simp only [List.length_nil]
      omega
  unfold Circuit.evalListing
  exact h.getD (by fun_prop) (.const false)

end Time

/-! ### Length of the listing -/

theorem size_entry_le {N v : ℕ} (e : Node N v) : size e.entry ≤ 3 * (N + v) + 10 := by
  rcases e with ⟨j, b⟩ | b | ⟨a, b⟩ | ⟨a, b⟩
  · have := j.isLt
    simp [Node.entry]
    omega
  · simp [Node.entry]
  · have := a.isLt
    have := b.isLt
    simp [Node.entry]
    omega
  · have := a.isLt
    have := b.isLt
    simp [Node.entry]
    omega

/-- The listing of a circuit is polynomial in its input terminals and nodes. -/
theorem size_circuit_le {N : ℕ} (C : Circuit N) :
    size (⟨N, C⟩ : Σ N, Circuit N) ≤ (N + C.size + 2) ^ 8 := by
  have h₁ : size (List.ofFn fun v => (C.node v).entry) ≤
      C.size * (2 * (3 * (N + C.size) + 10) + 2) + 1 := by
    refine (size_list_le (m := 3 * (N + C.size) + 10) fun e he => ?_).trans_eq (by simp)
    obtain ⟨v, rfl⟩ := (List.mem_ofFn' _ _).mp he
    have := v.isLt
    exact (size_entry_le _).trans (by omega)
  have h₂ : size (⟨N, C⟩ : Σ N, Circuit N) = size C.listing := rfl
  have h₃ := C.output.isLt
  have key (s : ℕ) : 2 * (N + 1) + (2 * (s * (2 * (3 * (N + s) + 10) + 2) + 1) + (s + 1) + 1) + 1 ≤
      (N + s + 2) ^ 2 * 2 ^ 6 := by nlinarith
  rw [h₂, Circuit.listing, size_prod, size_prod, size_nat, size_nat]
  calc _ ≤ 2 * (N + 1) + (2 * (C.size * (2 * (3 * (N + C.size) + 10) + 2) + 1) +
        (C.size + 1) + 1) + 1 := by omega
    _ ≤ (N + C.size + 2) ^ 2 * 2 ^ 6 := key _
    _ ≤ (N + C.size + 2) ^ 2 * (N + C.size + 2) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
    _ = _ := (pow_add _ 2 6).symm

/-! ### Proposition 5.3 -/

/-- The relation `K(W) = 1`, with explicit input `K`. -/
def Satisfies (K : Σ N, Circuit N) (W : List Bool) : Bool :=
  decide (W.length = K.2.listing.1) && Circuit.evalListing K.2.listing W

theorem satisfies_iff {N : ℕ} (K : Circuit N) (W : Word N) :
    Satisfies ⟨N, K⟩ W.list = true ↔ K.eval W = true := by
  rw [Satisfies, Circuit.evalListing_listing]
  simp [Circuit.listing]

/-- **Proposition 5.3**, for all circuits at once. "Apply Paradise … to the NP relation `K(W)=1`
with explicit input `K`." The fields of `UniformTest` contain the clauses on polynomial time. -/
theorem exists_circuitTest (hPCPP : StrongCanonicalPCPP) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ q, 1 ≤ q ∧
      Nonempty (UniformTest (Σ N, Circuit N) (fun K => K.2.listing.1) Satisfies δ q) := by
  refine exists_uniformTest hPCPP ?_ ?_ (fun K W h => ?_) hδ hδ'
  · unfold Satisfies
    exact Feasible.polyTime (by fun_prop)
  · exact Feasible.polyTime (f := fun K : Σ N, Circuit N => K.2.listing.1) (by fun_prop)
  · rw [Satisfies, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- **Proposition 5.3** (circuit proximity test), from the cited theorem. The description length of
`K` is measured by its input terminals and nodes. "The test uses `q = O_δ(1)` nonadaptive probes",
on a tape of `O_δ(log(M+2))` bits. -/
theorem exists_proximityTest (hPCPP : StrongCanonicalPCPP) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ q c : ℕ, 1 ≤ q ∧ ∀ (n : ℕ) (K : Circuit n),
      ∃ Q : ProximityTest (Fin n) (fun W => K.eval W = true) δ q,
        Q.tape ≤ c * Nat.clog 2 (n + K.size + 2) ∧ Q.last + 1 ≤ (n + K.size + 2) ^ c := by
  obtain ⟨q, hq, ⟨U⟩⟩ := exists_circuitTest hPCPP hδ hδ'
  refine ⟨q, U.width * 9, hq, fun n K => ?_⟩
  have hsize : size (⟨n, K⟩ : Σ N, Circuit N) + 2 ≤ (n + K.size + 2) ^ 9 := by
    have h₁ := size_circuit_le K
    have h₂ : 2 ≤ (n + K.size + 2) ^ 8 :=
      le_trans (by omega : 2 ≤ n + K.size + 2) (Nat.le_self_pow (by omega) _)
    have h₃ : (n + K.size + 2) ^ 8 * 2 ≤ (n + K.size + 2) ^ 8 * (n + K.size + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    generalize (n + K.size + 2) ^ 8 = X at *
    omega
  refine ⟨(U.test ⟨n, K⟩).congr (Equiv.refl _) fun W => satisfies_iff K W, ?_, ?_⟩
  · refine (U.tape_le ⟨n, K⟩).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (hsize.trans ?_))
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) 9
  · refine (U.last_le ⟨n, K⟩).trans ((Nat.pow_le_pow_left hsize _).trans_eq ?_)
    rw [← pow_mul, mul_comm]

end TrulyConcurrentDebate
