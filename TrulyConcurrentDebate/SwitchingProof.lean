module

public import TrulyConcurrentDebate.Restriction

/-!
# A proof of the switching lemma

The paper uses Håstad's switching lemma in the proof of Lemma 3.4 and cites it as Lemma 3.3 of
Håstad (2014): "A width-`v` CNF or DNF has decision-tree depth at least `u` after restriction with
probability at most `(5pv)^u`". This file proves `SwitchingLemma 16`, which is the form that the
theorems of this project assume, with no hypothesis.

The proof is Razborov's encoding argument, weighted for a restriction that leaves each variable
free with probability `p`.

* A restriction is written as a partial assignment (`Partial`), and a term of the DNF in the same
  way, with `T i = some b` for the literal `x_i = b`. Its probability is the product `W p τ` of `p`
  for each free variable and `(1-p)/2` for each fixed one (`expect_restriction`).
* The canonical decision tree queries the free variables of the first term that is not falsified,
  and continues on each answer. If the restricted function has no tree of depth below `u`, the
  canonical tree has a path along some word `π` with at least `u` queries (`Valid`,
  `tree_of_not_valid`).
* `enc` fixes the `u` queried variables so that each term on the path is satisfied in turn, and
  records for each of them its rank in its term, whether it ends its block, and its value on the
  path. This changes the weight by `(2p/(1-p))^u` (`enc_weight`) and is injective on bad
  restrictions (`enc_injective`). There are at most `(4v)^u` records, so the bad restrictions have
  probability at most `(8pv/(1-p))^u ≤ (16pv)^u` when `p ≤ 1/2`.
-/

@[expose] public section

namespace TrulyConcurrentDebate

namespace Switching

variable {n : ℕ}

/-! ### Partial assignments and terms -/

/-- A partial assignment: `none` marks a free variable. A term of a DNF is written the same way:
`T i = some b` is the literal `x_i = b`. -/
abbrev Partial (n : ℕ) := Fin n → Option Bool

/-- The word that agrees with `τ` where `τ` is fixed and with `x` elsewhere. -/
def fill (τ : Partial n) (x : Word n) : Word n := fun i => (τ i).getD (x i)

/-- The partial assignment of a restriction `(R, y)`. -/
def ofRestriction (ρ : Word n × Word n) : Partial n :=
  fun i => if ρ.1 i then none else some (ρ.2 i)

theorem restrict_eq_fill (ρ : Word n × Word n) (x : Word n) :
    restrict ρ x = fill (ofRestriction ρ) x := by
  funext i
  unfold restrict fill ofRestriction
  split_ifs <;> rfl

/-- `x` satisfies the term `T`. -/
def Sat (T : Partial n) (x : Word n) : Prop := ∀ i b, T i = some b → x i = b

/-- `x` satisfies some term of the DNF `F`. -/
def SatF (F : List (Partial n)) (x : Word n) : Prop := ∃ T ∈ F, Sat T x

/-- `τ` falsifies the term `T`. -/
def Falsified (T τ : Partial n) : Prop := ∃ i b, T i = some b ∧ τ i = some (!b)

instance (T τ : Partial n) : Decidable (Falsified T τ) := by
  unfold Falsified
  infer_instance

/-- The number of literals of a term. -/
def width (T : Partial n) : ℕ := (Finset.univ.filter fun i => (T i).isSome).card

/-- `ρ` agrees with `τ` wherever `τ` is fixed. -/
def Extends (τ ρ : Partial n) : Prop := ∀ i b, τ i = some b → ρ i = some b

theorem Falsified.mono {T τ ρ : Partial n} (h : Falsified T τ) (hρ : Extends τ ρ) :
    Falsified T ρ := by
  obtain ⟨i, b, h₁, h₂⟩ := h
  exact ⟨i, b, h₁, hρ i _ h₂⟩

/-- The first term of the DNF that `τ` does not falsify. -/
def firstLive (F : List (Partial n)) (τ : Partial n) : Option (Partial n) :=
  F.find? fun T => !decide (Falsified T τ)

theorem firstLive_spec {F : List (Partial n)} {τ T : Partial n} (h : firstLive F τ = some T) :
    T ∈ F ∧ ¬ Falsified T τ ∧ ∃ as bs, F = as ++ T :: bs ∧ ∀ a ∈ as, Falsified a τ := by
  have hm := List.mem_of_find?_eq_some h
  rw [firstLive, List.find?_eq_some_iff_append] at h
  obtain ⟨h₁, as, bs, hF, has⟩ := h
  refine ⟨hm, by simpa using h₁, as, bs, hF, fun a ha => ?_⟩
  simpa using has a ha

theorem firstLive_eq_none {F : List (Partial n)} {τ : Partial n} (h : firstLive F τ = none) :
    ∀ T ∈ F, Falsified T τ := by
  rw [firstLive, List.find?_eq_none] at h
  intro T hT
  simpa using h T hT

theorem firstLive_of_extends {F : List (Partial n)} {τ ρ T : Partial n}
    (h : firstLive F τ = some T) (hρ : Extends τ ρ) (hT : ¬ Falsified T ρ) :
    firstLive F ρ = some T := by
  obtain ⟨-, -, as, bs, hF, has⟩ := firstLive_spec h
  rw [firstLive, List.find?_eq_some_iff_append]
  refine ⟨by simpa using hT, as, bs, hF, fun a ha => ?_⟩
  simpa using (has a ha).mono hρ

/-- The variables of `T` that `τ` leaves free, in increasing order. -/
def free (T τ : Partial n) : List (Fin n) :=
  (List.finRange n).filter fun i => (T i).isSome && (τ i).isNone

theorem mem_free {T τ : Partial n} {i : Fin n} : i ∈ free T τ ↔ (T i).isSome ∧ τ i = none := by
  simp [free, Option.isNone_iff_eq_none]

theorem nodup_free (T τ : Partial n) : (free T τ).Nodup :=
  (List.nodup_finRange n).filter _

/-- `τ` with the variables in `S` taken from `v`. -/
def override (τ : Partial n) (S : List (Fin n)) (v : Partial n) : Partial n :=
  fun i => if i ∈ S then v i else τ i

/-- `τ` with the variables in `S` set as in `π`. -/
def setWord (τ : Partial n) (S : List (Fin n)) (π : Word n) : Partial n :=
  override τ S fun i => some (π i)

theorem override_of_mem {τ v : Partial n} {S : List (Fin n)} {i : Fin n} (h : i ∈ S) :
    override τ S v i = v i := by simp [override, h]

theorem override_of_not_mem {τ v : Partial n} {S : List (Fin n)} {i : Fin n} (h : i ∉ S) :
    override τ S v i = τ i := by simp [override, h]

/-! ### The canonical decision tree -/

/-- The canonical decision tree of the DNF `F` under `τ` has a path along `π` with at least `k`
queries. The tree queries the free variables `S` of the first term `T` that `τ` does not falsify,
and continues under `τ` with `S` set as in `π`. -/
def Valid (F : List (Partial n)) : ℕ → Partial n → Word n → Prop
  | 0, _, _ => True
  | k + 1, τ, π => ∃ T, firstLive F τ = some T ∧ free T τ ≠ [] ∧
      (k + 1 ≤ (free T τ).length ∨
        Valid F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π)
termination_by k => k
decreasing_by omega

theorem valid_succ {F : List (Partial n)} {k : ℕ} {τ : Partial n} {π : Word n} :
    Valid F (k + 1) τ π ↔ ∃ T, firstLive F τ = some T ∧ free T τ ≠ [] ∧
      (k + 1 ≤ (free T τ).length ∨
        Valid F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π) := by
  rw [Valid]

/-- A path depends only on the values of `π` at the variables that `τ` leaves free. -/
theorem Valid.congr {F : List (Partial n)} {k : ℕ} {τ : Partial n} {π π' : Word n}
    (h : Valid F k τ π) (hπ : ∀ i, τ i = none → π i = π' i) : Valid F k τ π' := by
  induction k using Nat.strong_induction_on generalizing τ with
  | _ k ih =>
  rcases k with _ | k
  · rw [Valid]
    trivial
  obtain ⟨T, hT, hS, hk⟩ := valid_succ.mp h
  have hset : setWord τ (free T τ) π = setWord τ (free T τ) π' := by
    funext i
    by_cases hi : i ∈ free T τ
    · rw [setWord, setWord, override_of_mem hi, override_of_mem hi, hπ i (mem_free.mp hi).2]
    · rw [setWord, setWord, override_of_not_mem hi, override_of_not_mem hi]
  refine valid_succ.mpr ⟨T, hT, hS, hk.imp_right fun hv => ?_⟩
  rw [← hset]
  refine ih _ (by omega) hv fun i hi => hπ i ?_
  by_cases hm : i ∈ free T τ
  · simp [setWord, override_of_mem hm] at hi
  · rwa [setWord, override_of_not_mem hm] at hi

/-- A tree that reads variable `0` until depth `d` and returns `b`. -/
def leafTree [NeZero n] {T : Type} (b : T) : (d : ℕ) → ReadTree n T d
  | 0 => b
  | d + 1 => (0, fun _ => leafTree b d)

theorem eval_leafTree [NeZero n] {T : Type} (b : T) (x : Word n) :
    (d : ℕ) → (leafTree b d).eval x = b
  | 0 => rfl
  | d + 1 => eval_leafTree b x d

/-- A tree of depth at most `u` can be read as a tree of depth exactly `u`. -/
theorem exists_tree [NeZero n] {u : ℕ} {f : Word n → Prop} (h : HasTree u f) :
    ∃ t : ReadTree n Bool u, ∀ x, t.eval x = true ↔ f x := by
  obtain ⟨k, hk, t, ht⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, u = d + k := ⟨u - k, by omega⟩
  exact ⟨t.bind fun b => leafTree b d, fun x => by rw [ReadTree.eval_bind, eval_leafTree, ht]⟩

/-- Query one variable, then continue with a tree for each answer. -/
theorem hasTree_query [NeZero n] {m : ℕ} (i : Fin n) (f : Bool → Word n → Prop)
    (h : ∀ b, HasTree m (f b)) : HasTree (m + 1) fun x => f (x i) x := by
  choose t ht using fun b => exists_tree (h b)
  exact ⟨m + 1, le_rfl, (i, t), fun x => ht (x i) x⟩

/-- Query the variables of `S` in turn, then continue with a tree for the answers. -/
theorem hasTree_of_list {j : ℕ} : (S : List (Fin n)) → (g : Word n → Word n → Prop) →
    (∀ π π', (∀ i ∈ S, π i = π' i) → g π = g π') → (∀ π, HasTree j (g π)) →
    HasTree (S.length + j) fun x => g x x
  | [], g, hg, h => ((h fun _ => false).mono (by simp)).congr fun x => by
      rw [hg x (fun _ => false) (by simp)]
  | i :: S, g, hg, h => by
    have : NeZero n := NeZero.of_pos i.pos
    have hq := hasTree_query (m := S.length + j) i (fun b x => g (Function.update x i b) x)
      fun b => hasTree_of_list S (fun π => g (Function.update π i b))
        (fun π π' hππ' => hg _ _ fun l hl => by
          by_cases hli : l = i
          · subst hli
            simp
          · rw [Function.update_of_ne hli, Function.update_of_ne hli]
            exact hππ' l ((List.mem_cons.mp hl).resolve_left hli))
        fun π => h _
    refine (hq.mono (by simp only [List.length_cons]; omega)).congr fun x => ?_
    simp

theorem fill_setWord_free {T τ : Partial n} (x : Word n) :
    fill (setWord τ (free T τ) x) x = fill τ x := by
  funext i
  by_cases hi : i ∈ free T τ
  · rw [fill, fill, setWord, override_of_mem hi, (mem_free.mp hi).2]
    rfl
  · rw [fill, fill, setWord, override_of_not_mem hi]

/-- If the canonical tree has no path of length `k`, the restricted function has a decision tree
of depth less than `k`. -/
theorem tree_of_not_valid (F : List (Partial n)) (k : ℕ) :
    ∀ τ : Partial n, (∀ π, ¬ Valid F k τ π) →
      ∃ j < k, HasTree j fun x => SatF F (fill τ x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ h
  rcases k with _ | k
  · exact absurd (by rw [Valid]; trivial) (h fun _ => false)
  rcases hT : firstLive F τ with _ | T
  · refine ⟨0, by omega, (HasTree.const n False).congr fun x => ?_⟩
    simp only [iff_false, SatF, not_exists, not_and]
    intro T hT' hsat
    obtain ⟨i, b, h₁, h₂⟩ := firstLive_eq_none hT T hT'
    have := hsat i b h₁
    rw [fill, h₂] at this
    simp at this
  obtain ⟨hTF, hTτ, -⟩ := firstLive_spec hT
  by_cases hS : free T τ = []
  · refine ⟨0, by omega, (HasTree.const n True).congr fun x => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    refine ⟨T, hTF, fun i b hi => ?_⟩
    rcases hτi : τ i with _ | b'
    · have : i ∈ free T τ := mem_free.mpr ⟨by simp [hi], hτi⟩
      simp [hS] at this
    · have hb : b' = b := by
        by_contra hne
        exact hTτ ⟨i, b, hi, by rw [hτi]; cases b <;> cases b' <;> simp_all⟩
      rw [fill, hτi, hb]
      rfl
  by_cases hlen : k + 1 ≤ (free T τ).length
  · exact absurd (valid_succ.mpr ⟨T, hT, hS, Or.inl hlen⟩) (h fun _ => false)
  have hpos : 0 < (free T τ).length := List.length_pos_iff.mpr hS
  set k' := k - ((free T τ).length - 1) with hk'
  have hnot (π₀ π : Word n) : ¬ Valid F k' (setWord τ (free T τ) π₀) π := fun hv => by
    let π' : Word n := fun i => if i ∈ free T τ then π₀ i else π i
    have hset : setWord τ (free T τ) π' = setWord τ (free T τ) π₀ := by
      funext i
      by_cases hi : i ∈ free T τ
      · simp [setWord, override_of_mem hi, π', hi]
      · simp [setWord, override_of_not_mem hi]
    refine h π' (valid_succ.mpr ⟨T, hT, hS, Or.inr ?_⟩)
    rw [hset]
    refine hv.congr fun i hi => ?_
    have : i ∉ free T τ := fun hm => by
      simp [setWord, override_of_mem hm] at hi
    simp [π', this]
  have hsub (π : Word n) : HasTree (k' - 1) fun x => SatF F (fill (setWord τ (free T τ) π) x) := by
    obtain ⟨j, hj, ht⟩ := ih k' (by omega) _ (hnot π)
    exact ht.mono (by omega)
  have htree := hasTree_of_list (free T τ)
    (fun π x => SatF F (fill (setWord τ (free T τ) π) x))
    (fun π π' hππ' => by
      have : setWord τ (free T τ) π = setWord τ (free T τ) π' := by
        funext i
        by_cases hi : i ∈ free T τ
        · rw [setWord, setWord, override_of_mem hi, override_of_mem hi, hππ' i hi]
        · rw [setWord, setWord, override_of_not_mem hi, override_of_not_mem hi]
      rw [this]) hsub
  refine ⟨(free T τ).length + (k' - 1), by omega, htree.congr fun x => ?_⟩
  simp only [fill_setWord_free]

/-! ### The encoding -/

/-- The rank of a variable among the variables of a term. -/
def rank (T : Partial n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => (T j).isSome ∧ j < i).card

theorem rank_lt_rank {T : Partial n} {i j : Fin n} (hi : (T i).isSome) (hij : i < j) :
    rank T i < rank T j := by
  refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨hl.1, hl.2.trans hij⟩
  · have := h (by simp [hi, hij] : i ∈ Finset.univ.filter fun l => (T l).isSome ∧ l < j)
    simp at this

theorem rank_injective {T : Partial n} {i j : Fin n} (hi : (T i).isSome) (hj : (T j).isSome)
    (h : rank T i = rank T j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (rank_lt_rank hi hij).ne
  · exact hij
  · exact absurd h (rank_lt_rank hj hij).ne'

theorem rank_lt_width {T : Partial n} {i : Fin n} (hi : (T i).isSome) : rank T i < width T := by
  refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.1
  · have := h (by simp [hi] : i ∈ Finset.univ.filter fun l => (T l).isSome)
    simp at this

/-- The record of a block of queried variables: for each, its rank in the term, whether it is the
last of the block, and its value on the path. -/
def block (T : Partial n) (π : Word n) : List (Fin n) → List (ℕ × Bool × Bool)
  | [] => []
  | [i] => [(rank T i, true, π i)]
  | i :: j :: l => (rank T i, false, π i) :: block T π (j :: l)

theorem length_block (T : Partial n) (π : Word n) :
    (A : List (Fin n)) → (block T π A).length = A.length
  | [] => rfl
  | [_] => rfl
  | _ :: j :: l => by simp [block, length_block T π (j :: l)]

theorem mem_block {T : Partial n} {π : Word n} :
    {A : List (Fin n)} → {e : ℕ × Bool × Bool} → e ∈ block T π A → ∃ i ∈ A, e.1 = rank T i
  | [], _, h => by simp [block] at h
  | [i], _, h => by
    simp only [block, List.mem_singleton] at h
    exact ⟨i, by simp, by rw [h]⟩
  | i :: j :: l, e, h => by
    simp only [block, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by simp, rfl⟩
    · obtain ⟨m, hm, he⟩ := mem_block (A := j :: l) (by simpa [List.mem_cons] using h)
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

/-- A record followed by more entries determines its block. -/
theorem block_append_inj {T : Partial n} {π π' : Word n} :
    {A A' : List (Fin n)} → {R R' : List (ℕ × Bool × Bool)} → A ≠ [] → A' ≠ [] →
    block T π A ++ R = block T π' A' ++ R' →
    A.map (fun i => (rank T i, π i)) = A'.map (fun i => (rank T i, π' i)) ∧ R = R'
  | [], _, _, _, h, _, _ => absurd rfl h
  | _, [], _, _, _, h, _ => absurd rfl h
  | [i], [i'], R, R', _, _, h => by
    simp only [block, List.singleton_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
    simp [h.1.1, h.1.2, h.2]
  | [i], i' :: j' :: l', R, R', _, _, h => by
    simp [block] at h
  | i :: j :: l, [i'], R, R', _, _, h => by
    simp [block] at h
  | i :: j :: l, i' :: j' :: l', R, R', _, _, h => by
    simp only [block, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨hm, hR⟩ := block_append_inj (A := j :: l) (A' := j' :: l') (by simp) (by simp) h.2
    refine ⟨?_, hR⟩
    rw [List.map_cons, hm, h.1.1, h.1.2]
    rfl

/-- Equal records of variables of one term are records of the same variables. -/
theorem eq_of_map_rank {T : Partial n} {π π' : Word n} :
    {A A' : List (Fin n)} → (∀ i ∈ A, (T i).isSome) → (∀ i ∈ A', (T i).isSome) →
    A.map (fun i => (rank T i, π i)) = A'.map (fun i => (rank T i, π' i)) →
    A = A' ∧ ∀ i ∈ A, π i = π' i
  | [], [], _, _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | i :: A, i' :: A', hA, hA', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have hi : i = i' := rank_injective (hA i (by simp)) (hA' i' (by simp)) h.1.1
    subst hi
    obtain ⟨rfl, hπ⟩ := eq_of_map_rank (fun l hl => hA l (by simp [hl]))
      (fun l hl => hA' l (by simp [hl])) h.2
    refine ⟨rfl, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h.1.2
    · exact hπ l hl

/-- Razborov's encoding of a path of length `k` along `π` from `τ`: the queried variables are fixed
so that the terms on the path are satisfied in turn, and each queried variable is recorded by its
rank in its term, the end of its block and its value on the path. -/
def enc (F : List (Partial n)) : ℕ → Partial n → Word n → Partial n × List (ℕ × Bool × Bool)
  | 0, τ, _ => (τ, [])
  | k + 1, τ, π => match firstLive F τ with
    | none => (τ, [])
    | some T =>
      if k + 1 ≤ (free T τ).length then
        (override τ ((free T τ).take (k + 1)) T, block T π ((free T τ).take (k + 1)))
      else
        (override (enc F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π).1
          (free T τ) T,
          block T π (free T τ) ++
            (enc F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π).2)
termination_by k => k
decreasing_by omega

variable {F : List (Partial n)}

theorem enc_zero (τ : Partial n) (π : Word n) : enc F 0 τ π = (τ, []) := by
  rw [enc]

theorem enc_last {k : ℕ} {τ T : Partial n} {π : Word n} (hT : firstLive F τ = some T)
    (h : k + 1 ≤ (free T τ).length) :
    enc F (k + 1) τ π =
      (override τ ((free T τ).take (k + 1)) T, block T π ((free T τ).take (k + 1))) := by
  rw [enc]
  simp only [hT, h, ↓reduceIte]

theorem enc_step {k : ℕ} {τ T : Partial n} {π : Word n} (hT : firstLive F τ = some T)
    (h : ¬ k + 1 ≤ (free T τ).length) :
    enc F (k + 1) τ π =
      (override (enc F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π).1
        (free T τ) T,
        block T π (free T τ) ++
          (enc F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π).2) := by
  rw [enc]
  simp only [hT, h, ↓reduceIte]

theorem extends_setWord {τ : Partial n} {T : Partial n} (π : Word n) :
    Extends τ (setWord τ (free T τ) π) := fun i b hi => by
  have : i ∉ free T τ := fun hm => by simp [(mem_free.mp hm).2] at hi
  rw [setWord, override_of_not_mem this, hi]

/-- The encoding keeps the fixed variables of `τ`. -/
theorem enc_extends (k : ℕ) : ∀ {τ : Partial n} {π : Word n}, Valid F k τ π →
    Extends τ (enc F k τ π).1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ π hv
  rcases k with _ | k
  · rw [enc_zero]
    exact fun _ _ h => h
  obtain ⟨T, hT, hS, hk⟩ := valid_succ.mp hv
  intro i b hi
  have hni : i ∉ free T τ := fun hm => by simp [(mem_free.mp hm).2] at hi
  by_cases hlen : k + 1 ≤ (free T τ).length
  · rw [enc_last hT hlen]
    exact (override_of_not_mem fun hm => hni (List.mem_of_mem_take hm)).trans hi
  · rw [enc_step hT hlen]
    have hrec := ih _ (by omega) (hk.resolve_left hlen)
    exact (override_of_not_mem hni).trans (hrec i b (extends_setWord (T := T) π i b hi))

/-- The encoding satisfies the first term that `τ` does not falsify, which stays the first. -/
theorem enc_firstLive {k : ℕ} {τ T : Partial n} {π : Word n} (hv : Valid F (k + 1) τ π)
    (hT : firstLive F τ = some T) : firstLive F (enc F (k + 1) τ π).1 = some T := by
  obtain ⟨T', hT', hS, hk⟩ := valid_succ.mp hv
  obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
  obtain ⟨-, hTτ, -⟩ := firstLive_spec hT
  refine firstLive_of_extends hT (enc_extends _ hv) ?_
  rintro ⟨i, b, hTi, hi⟩
  rcases hτi : τ i with _ | b'
  · have hm : i ∈ free T τ := mem_free.mpr ⟨by simp [hTi], hτi⟩
    by_cases hlen : k + 1 ≤ (free T τ).length
    · rw [enc_last hT hlen] at hi
      dsimp only at hi
      by_cases ht : i ∈ (free T τ).take (k + 1)
      · rw [override_of_mem ht, hTi] at hi
        cases b <;> simp at hi
      · rw [override_of_not_mem ht, hτi] at hi
        simp at hi
    · rw [enc_step hT hlen] at hi
      dsimp only at hi
      rw [override_of_mem hm, hTi] at hi
      cases b <;> simp at hi
  · have hb : b' = b := by
      by_contra hne
      exact hTτ ⟨i, b, hTi, by rw [hτi]; cases b <;> cases b' <;> simp_all⟩
    have := enc_extends _ hv i b' hτi
    rw [this, hb] at hi
    cases b <;> simp at hi

/-- The weight of a partial assignment: `p` for each free variable and `(1-p)/2` for each fixed
one. -/
noncomputable def wt (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- The probability of a partial assignment under the random restriction. -/
noncomputable def W (p : ℝ) (τ : Partial n) : ℝ := ∏ i, wt p (τ i)

theorem W_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (τ : Partial n) : 0 ≤ W p τ :=
  Finset.prod_nonneg fun i _ => by
    cases τ i with
    | none => exact h₀
    | some _ => simp only [wt]; linarith

/-- Fixing `m` free variables multiplies the weight by `((1-p)/2/p)^m`. -/
theorem W_override_free (p : ℝ) {τ v : Partial n} {S : List (Fin n)} (hS : S.Nodup)
    (hfree : ∀ i ∈ S, τ i = none) (hv : ∀ i ∈ S, (v i).isSome) :
    W p τ * ((1 - p) / 2) ^ S.length = W p (override τ S v) * p ^ S.length := by
  classical
  have hc := List.toFinset_card_of_nodup hS
  rw [W, W, ← Finset.prod_mul_prod_compl S.toFinset, ← Finset.prod_mul_prod_compl S.toFinset]
  have h₁ : ∏ i ∈ S.toFinset, wt p (τ i) = p ^ S.length := by
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [hfree i (List.mem_toFinset.mp hi)]; rfl
  have h₂ : ∏ i ∈ S.toFinset, wt p (override τ S v i) = ((1 - p) / 2) ^ S.length := by
    rw [← hc, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hm := List.mem_toFinset.mp hi
    rw [override_of_mem hm]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hv i hm)
    rw [hb]
    rfl
  have h₃ : ∏ i ∈ S.toFinsetᶜ, wt p (override τ S v i) = ∏ i ∈ S.toFinsetᶜ, wt p (τ i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [override_of_not_mem fun hm => (Finset.mem_compl.mp hi) (List.mem_toFinset.mpr hm)]
  rw [h₁, h₂, h₃]
  ring

/-- Changing the values of fixed variables keeps the weight. -/
theorem W_override_fixed (p : ℝ) {τ v : Partial n} {S : List (Fin n)}
    (h : ∀ i ∈ S, (τ i).isSome ∧ (v i).isSome) : W p (override τ S v) = W p τ :=
  Finset.prod_congr rfl fun i _ => by
    by_cases hm : i ∈ S
    · rw [override_of_mem hm]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hm).1
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (h i hm).2
      rw [hb, hb']
      rfl
    · rw [override_of_not_mem hm]

/-- The encoding fixes `k` free variables, so it multiplies the weight by `((1-p)/2/p)^k`. -/
theorem enc_weight (p : ℝ) (k : ℕ) : ∀ {τ : Partial n} {π : Word n}, Valid F k τ π →
    W p τ * ((1 - p) / 2) ^ k = W p (enc F k τ π).1 * p ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ π hv
  rcases k with _ | k
  · rw [enc_zero]
    simp
  obtain ⟨T, hT, hS, hk⟩ := valid_succ.mp hv
  have hpos : 0 < (free T τ).length := List.length_pos_iff.mpr hS
  by_cases hlen : k + 1 ≤ (free T τ).length
  · rw [enc_last hT hlen]
    have hl : ((free T τ).take (k + 1)).length = k + 1 := by simp [hlen]
    have := W_override_free p (v := T) (S := (free T τ).take (k + 1))
      ((nodup_free T τ).sublist (List.take_sublist _ _))
      (fun i hi => (mem_free.mp (List.mem_of_mem_take hi)).2)
      (fun i hi => (mem_free.mp (List.mem_of_mem_take hi)).1)
    rwa [hl] at this
  · rw [enc_step hT hlen]
    set k' := k - ((free T τ).length - 1)
    have hv' := hk.resolve_left hlen
    have h₁ : W p τ * ((1 - p) / 2) ^ (free T τ).length =
        W p (setWord τ (free T τ) π) * p ^ (free T τ).length :=
      W_override_free p (v := fun i => some (π i)) (nodup_free T τ)
        (fun i hi => (mem_free.mp hi).2) (fun i _ => rfl)
    have h₂ := ih k' (by omega) hv'
    have h₃ : W p (override (enc F k' (setWord τ (free T τ) π) π).1 (free T τ) T) =
        W p (enc F k' (setWord τ (free T τ) π) π).1 :=
      W_override_fixed p fun i hi => ⟨by
        rw [enc_extends k' hv' i (π i) (by rw [setWord, override_of_mem hi])]
        rfl, (mem_free.mp hi).1⟩
    rw [h₃]
    have hk1 : k + 1 = (free T τ).length + k' := by omega
    rw [hk1, pow_add, pow_add, ← mul_assoc, h₁, mul_right_comm, h₂]
    ring

/-- The record has one entry for each query, each a rank in a term of width at most `w`. -/
theorem enc_record {w : ℕ} (hw : ∀ T ∈ F, width T ≤ w) (k : ℕ) :
    ∀ {τ : Partial n} {π : Word n}, Valid F k τ π →
      (enc F k τ π).2.length = k ∧ ∀ e ∈ (enc F k τ π).2, e.1 < w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ π hv
  rcases k with _ | k
  · rw [enc_zero]
    simp
  obtain ⟨T, hT, hS, hk⟩ := valid_succ.mp hv
  have hTw := hw T (firstLive_spec hT).1
  have hrank {A : List (Fin n)} (hA : ∀ i ∈ A, i ∈ free T τ) (e : ℕ × Bool × Bool)
      (he : e ∈ block T π A) : e.1 < w := by
    obtain ⟨i, hi, he₁⟩ := mem_block he
    rw [he₁]
    exact (rank_lt_width (mem_free.mp (hA i hi)).1).trans_le hTw
  by_cases hlen : k + 1 ≤ (free T τ).length
  · rw [enc_last hT hlen]
    exact ⟨by rw [length_block]; simp [hlen],
      hrank (fun i hi => List.mem_of_mem_take hi)⟩
  · rw [enc_step hT hlen]
    obtain ⟨h₁, h₂⟩ := ih _ (by omega) (hk.resolve_left hlen)
    have hpos : 0 < (free T τ).length := List.length_pos_iff.mpr hS
    refine ⟨by rw [List.length_append, length_block, h₁]; omega, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hrank (fun i hi => hi) e he
    · exact h₂ e he

theorem eq_of_free {τ τ' : Partial n} {A : List (Fin n)} (hA : ∀ i ∈ A, τ i = none)
    (hA' : ∀ i ∈ A, τ' i = none) (h : ∀ i, i ∉ A → τ i = τ' i) : τ = τ' := by
  funext i
  by_cases hi : i ∈ A
  · rw [hA i hi, hA' i hi]
  · exact h i hi

/-- The encoding is injective on the restrictions with a path of length `k`. -/
theorem enc_injective (k : ℕ) : ∀ {τ τ' : Partial n} {π π' : Word n}, Valid F k τ π →
    Valid F k τ' π' → enc F k τ π = enc F k τ' π' → τ = τ' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro τ τ' π π' hv hv' he
  rcases k with _ | k
  · rw [enc_zero, enc_zero] at he
    exact congrArg Prod.fst he
  obtain ⟨T, hT, hS, hk⟩ := valid_succ.mp hv
  obtain ⟨T', hT', hS', hk'⟩ := valid_succ.mp hv'
  have hTT : T = T' := by
    have h₁ := enc_firstLive hv hT
    have h₂ := enc_firstLive hv' hT'
    rw [he] at h₁
    exact Option.some.inj (h₁.symm.trans h₂)
  subst hTT
  have hfr (τ : Partial n) (A : List (Fin n)) (hA : ∀ i ∈ A, i ∈ free T τ) :
      ∀ i ∈ A, (T i).isSome := fun i hi => (mem_free.mp (hA i hi)).1
  have htake {τ : Partial n} (h : free T τ ≠ []) : (free T τ).take (k + 1) ≠ [] := by
    simpa using h
  by_cases hlen : k + 1 ≤ (free T τ).length <;> by_cases hlen' : k + 1 ≤ (free T τ').length
  · rw [enc_last hT hlen, enc_last hT' hlen'] at he
    simp only [Prod.mk.injEq] at he
    have hb := block_append_inj (A := (free T τ).take (k + 1)) (A' := (free T τ').take (k + 1))
      (R := []) (R' := []) (htake hS) (htake hS') (by simpa using he.2)
    obtain ⟨hA, -⟩ := eq_of_map_rank (hfr τ _ fun i hi => List.mem_of_mem_take hi)
      (hfr τ' _ fun i hi => List.mem_of_mem_take hi) hb.1
    refine eq_of_free (A := (free T τ).take (k + 1))
      (fun i hi => (mem_free.mp (List.mem_of_mem_take hi)).2)
      (fun i hi => (mem_free.mp (List.mem_of_mem_take (hA ▸ hi))).2) fun i hi => ?_
    have := congrFun he.1 i
    rwa [override_of_not_mem hi, override_of_not_mem (hA ▸ hi)] at this
  · rw [enc_last hT hlen, enc_step hT' hlen'] at he
    simp only [Prod.mk.injEq] at he
    have hb := block_append_inj (A := (free T τ).take (k + 1)) (A' := free T τ') (R := [])
      (htake hS) hS' (by simpa using he.2)
    have := congrArg List.length hb.1
    simp only [List.length_map] at this
    simp at this
    omega
  · rw [enc_step hT hlen, enc_last hT' hlen'] at he
    simp only [Prod.mk.injEq] at he
    have hb := block_append_inj (A := free T τ) (A' := (free T τ').take (k + 1)) (R' := [])
      hS (htake hS') (by simpa using he.2)
    have := congrArg List.length hb.1
    simp only [List.length_map] at this
    simp at this
    omega
  · rw [enc_step hT hlen, enc_step hT' hlen'] at he
    simp only [Prod.mk.injEq] at he
    have hb := block_append_inj hS hS' he.2
    obtain ⟨hA, hπ⟩ := eq_of_map_rank (hfr τ _ fun i hi => hi) (hfr τ' _ fun i hi => hi) hb.1
    have hv₁ := hk.resolve_left hlen
    have hv₂ := hk'.resolve_left hlen'
    have hb₂ := hb.2
    rw [← hA] at hv₂ he hb₂
    have hrec : enc F (k - ((free T τ).length - 1)) (setWord τ (free T τ) π) π =
        enc F (k - ((free T τ).length - 1)) (setWord τ' (free T τ) π') π' := by
      refine Prod.ext (funext fun i => ?_) hb₂
      by_cases hi : i ∈ free T τ
      · rw [enc_extends _ hv₁ i (π i) (by rw [setWord, override_of_mem hi]),
          enc_extends _ hv₂ i (π' i) (by rw [setWord, override_of_mem hi]), hπ i hi]
      · have := congrFun he.1 i
        rwa [override_of_not_mem hi, override_of_not_mem hi] at this
    have hset := ih _ (by omega) hv₁ hv₂ hrec
    refine eq_of_free (A := free T τ) (fun i hi => (mem_free.mp hi).2)
      (fun i hi => (mem_free.mp (hA ▸ hi)).2) fun i hi => ?_
    have := congrFun hset i
    rwa [setWord, setWord, override_of_not_mem hi, override_of_not_mem hi] at this

/-! ### The law of the restriction -/

/-- The weights of all partial assignments add up to one. -/
theorem sum_W (p : ℝ) : ∑ τ : Partial n, W p τ = 1 := by
  classical
  simp only [W]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [wt]
  ring

/-- The expectation of a product of functions of the coordinates of the random restriction. -/
theorem expect_restriction_prod {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (φ : Fin n → Bool → Bool → ℝ) :
    expect (randomRestriction n p h₀ h₁) (fun ρ => ∏ i, φ i (ρ.1 i) (ρ.2 i)) =
      ∏ i, (p * ((φ i true true + φ i true false) / 2) +
        (1 - p) * ((φ i false true + φ i false false) / 2)) := by
  classical
  rw [expect_randomRestriction]
  have hin (R : Word n) : expect (uniform (Word n)) (fun y => ∏ i, φ i (R i) (y i)) =
      ∏ i, (φ i (R i) true + φ i (R i) false) / 2 := by
    rw [uniform_pi, expect_independent_prod (fun _ : Fin n => uniform Bool) fun i b => φ i (R i) b]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [expect_uniform, Fintype.sum_bool, Fintype.card_bool]
    norm_num
  dsimp only
  simp only [hin]
  rw [hiddenSet, expect_independent_prod (fun _ : Fin n => coin p h₀ h₁)
    fun i r => (φ i r true + φ i r false) / 2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [expect_coin]

/-- The random restriction leaves each variable free independently with probability `p` and fixes
the rest to independent fair bits, so its partial assignment has the law `W p`. -/
theorem expect_restriction {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (g : Partial n → ℝ) :
    expect (randomRestriction n p h₀ h₁) (fun ρ => g (ofRestriction ρ)) = ∑ τ, W p τ * g τ := by
  classical
  let φ (τ : Partial n) (i : Fin n) (r b : Bool) : ℝ :=
    if (if r then none else some b) = τ i then 1 else 0
  have hind (ρ : Word n × Word n) :
      g (ofRestriction ρ) = ∑ τ : Partial n, g τ * ∏ i, φ τ i (ρ.1 i) (ρ.2 i) := by
    have h (τ : Partial n) :
        (∏ i, φ τ i (ρ.1 i) (ρ.2 i)) = if ofRestriction ρ = τ then 1 else 0 := by
      simp only [φ]
      rw [Finset.prod_boole]
      simp [funext_iff, ofRestriction]
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hind]
  rw [expect_finset_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [expect_const_mul, mul_comm, expect_restriction_prod, W]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [φ]
  rcases τ i with _ | b
  · simp [wt]
  · cases b <;> simp [wt] <;> ring

/-! ### The DNF of a depth-two formula -/

/-- A formula of depth two with an OR at the root and bottom width at most `v` is a DNF whose terms
have at most `v` literals. Terms that no word satisfies are left out. -/
theorem exists_dnf {v S : ℕ} {f : Word n → Prop} (hf : HasFormula v 2 true S f) :
    ∃ F : List (Partial n), (∀ T ∈ F, width T ≤ v) ∧ ∀ x, f x ↔ SatF F x := by
  classical
  obtain ⟨ι, hι, s, g, hg, -, hfg⟩ := hf
  choose κ hκ l hcard hl using hg
  let P := Finset.univ.filter fun i : ι => ∃ x, ∀ j, (l i j).eval x = true
  let x₀ (i : ι) : Word n :=
    if h : ∃ x, ∀ j, (l i j).eval x = true then h.choose else fun _ => false
  have hx₀ (i : ι) (hi : i ∈ P) : ∀ j, (l i j).eval (x₀ i) = true := by
    have h := (Finset.mem_filter.mp hi).2
    simp only [x₀, h, ↓reduceDIte]
    exact h.choose_spec
  let term (i : ι) : Partial n := fun a => if ∃ j, a ∈ (l i j).support then some (x₀ i a) else none
  refine ⟨P.toList.map term, fun T hT => ?_, fun x => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hT
    refine (Finset.card_le_card (t := Finset.univ.biUnion fun j => (l i j).support)
      fun a ha => ?_).trans ((Finset.card_biUnion_le).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, term] at ha
      split_ifs at ha with h
      · simpa using h
      · simp at ha
    · refine (Finset.sum_le_sum fun j _ => Source.card_support_le (l i j)).trans ?_
      simpa using hcard i
  · have hsat (i : ι) (hi : i ∈ P) (x : Word n) :
        Sat (term i) x ↔ ∀ j, (l i j).eval x = true := by
      constructor
      · intro h j
        rw [← hx₀ i hi j]
        refine Source.eval_congr _ fun a ha => ?_
        exact h a _ (by simp only [term, show ∃ j, a ∈ (l i j).support from ⟨j, ha⟩,
          ↓reduceIte])
      · intro h a b hab
        simp only [term] at hab
        split_ifs at hab with ha
        obtain ⟨j, hj⟩ := ha
        cases hb : l i j with
        | const c => simp [hb, Source.support] at hj
        | bit a' c =>
          simp only [hb, Source.support, Finset.mem_singleton] at hj
          subst hj
          have h₁ := h j
          have h₂ := hx₀ i hi j
          rw [hb, Source.eval] at h₁ h₂
          rw [← Option.some.inj hab]
          cases hxa : x a <;> cases hya : x₀ i a <;> simp_all
    rw [hfg x, gate_true]
    constructor
    · rintro ⟨i, hi⟩
      rw [hl i x] at hi
      simp only [Bool.not_true, gate_false] at hi
      have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩
      exact ⟨term i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiP, rfl⟩, (hsat i hiP x).mpr hi⟩
    · rintro ⟨T, hT, hTx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
      have hiP := Finset.mem_toList.mp hi
      refine ⟨i, ?_⟩
      rw [hl i x]
      simp only [Bool.not_true, gate_false]
      exact (hsat i hiP x).mp hTx

/-! ### Counting the bad restrictions -/

open Classical in
/-- The restrictions with a path of length `u` weigh at most `(2p/(1-p))^u (4w)^u`, written without
division. -/
theorem sum_bad_le {F : List (Partial n)} {w u : ℕ} (hw : ∀ T ∈ F, width T ≤ w) {p : ℝ}
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Partial n => ∃ π, Valid F u τ π), W p τ) *
      ((1 - p) / 2) ^ u ≤ p ^ u * (4 * w) ^ u := by
  set B := Finset.univ.filter fun τ : Partial n => ∃ π, Valid F u τ π
  let e : Partial n → Partial n × List (ℕ × Bool × Bool) := fun τ =>
    if h : ∃ π, Valid F u τ π then enc F u τ h.choose else (τ, [])
  have he (τ : Partial n) (hτ : τ ∈ B) : ∃ π, Valid F u τ π ∧ e τ = enc F u τ π := by
    have h := (Finset.mem_filter.mp hτ).2
    exact ⟨h.choose, h.choose_spec, by simp only [e, h, ↓reduceDIte]⟩
  let L : Finset (List (ℕ × Bool × Bool)) :=
    (Finset.univ : Finset (Fin u → Fin w × Bool × Bool)).image fun a =>
      List.ofFn fun j => ((a j).1.val, (a j).2)
  have hL : (L.card : ℝ) ≤ (4 * w) ^ u := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin u → Fin w × Bool × Bool)))
      (f := fun a => List.ofFn fun j => ((a j).1.val, (a j).2))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin] at this
    calc (L.card : ℝ) ≤ ((w * (2 * 2)) ^ u : ℕ) := by exact_mod_cast this
      _ = (4 * w) ^ u := by push_cast; ring
  have hmemL (l : List (ℕ × Bool × Bool)) (hl : l.length = u) (hlt : ∀ x ∈ l, x.1 < w) :
      l ∈ L := by
    subst hl
    refine Finset.mem_image.mpr ⟨fun j => (⟨l[j].1, hlt _ (List.getElem_mem _)⟩, l[j].2),
      Finset.mem_univ _, ?_⟩
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  have hinj : Set.InjOn e B := by
    intro τ hτ τ' hτ' h
    obtain ⟨π, hπ, hτe⟩ := he τ hτ
    obtain ⟨π', hπ', hτe'⟩ := he τ' hτ'
    exact enc_injective u hπ hπ' (hτe.symm.trans (h.trans hτe'))
  have hsub : B.image e ⊆ Finset.univ ×ˢ L := by
    intro x hx
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨π, hπ, hτe⟩ := he τ hτ
    obtain ⟨h₁, h₂⟩ := enc_record hw u hπ
    rw [hτe]
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmemL _ h₁ h₂⟩
  calc (∑ τ ∈ B, W p τ) * ((1 - p) / 2) ^ u = ∑ τ ∈ B, W p τ * ((1 - p) / 2) ^ u :=
        Finset.sum_mul _ _ _
    _ = ∑ τ ∈ B, W p (e τ).1 * p ^ u := Finset.sum_congr rfl fun τ hτ => by
        obtain ⟨π, hπ, hτe⟩ := he τ hτ
        rw [hτe]
        exact enc_weight p u hπ
    _ = (∑ x ∈ B.image e, W p x.1) * p ^ u := by
        rw [Finset.sum_image hinj, Finset.sum_mul]
    _ ≤ (∑ x ∈ Finset.univ ×ˢ L, W p x.1) * p ^ u :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun x _ _ => W_nonneg h₀ h₁ x.1) (pow_nonneg h₀ u)
    _ = L.card * p ^ u := by
        rw [Finset.sum_product, ← Finset.sum_comm' (fun _ _ => Iff.rfl)]
        simp [Finset.sum_const, sum_W]
    _ ≤ p ^ u * (4 * w) ^ u := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hL (pow_nonneg h₀ u)

/-- A DNF whose terms have no literals has no path of positive length. -/
theorem not_valid_of_width_zero {F : List (Partial n)} (hw : ∀ T ∈ F, width T ≤ 0) {k : ℕ}
    (τ : Partial n) (π : Word n) : ¬ Valid F (k + 1) τ π := by
  intro hv
  obtain ⟨T, hT, hS, -⟩ := valid_succ.mp hv
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hS
  have := rank_lt_width (mem_free.mp hi).1
  have := hw T (firstLive_spec hT).1
  omega

end Switching

open Switching in
/-- **The switching lemma**, proved. The paper cites it in the proof of Lemma 3.4 from Håstad
(2014), Lemma 3.3: "A width-`v` CNF or DNF has decision-tree depth at least `u` after restriction
with probability at most `(5pv)^u`". This is the form with the constant `16` that the theorems of
this project assume, as `SwitchingLemma 16`. By Razborov's encoding the bad restrictions have
probability at most `(8pv/(1-p))^u`, which is at most `(16pv)^u` for `p ≤ 1/2`, and the bound is
trivial for larger `p`. -/
theorem switching_lemma : SwitchingLemma 16 := by
  intro n v u S f hf p h₀ h₁
  classical
  rcases u with _ | u
  · simp
  obtain ⟨F, hFw, hF⟩ := exists_dnf hf
  by_cases hbig : 1 ≤ 16 * p * v
  · exact (Pr_le_one _ _).trans (one_le_pow₀ hbig)
  replace hbig := not_le.mp hbig
  have hsub : {ρ : Word n × Word n | ¬ ∃ k < u + 1, HasTree k fun x => f (restrict ρ x)} ⊆
      {ρ | ∃ π, Valid F (u + 1) (ofRestriction ρ) π} := by
    intro ρ hρ
    by_contra hne
    obtain ⟨j, hj, ht⟩ := tree_of_not_valid F (u + 1) _ fun π hπ => hne ⟨π, hπ⟩
    exact hρ ⟨j, hj, ht.congr fun x => by rw [restrict_eq_fill, hF]⟩
  refine (Pr_mono _ hsub).trans ?_
  rw [Pr_eq_expect]
  refine Eq.trans_le
    (expect_restriction h₀ h₁ fun τ => if ∃ π, Valid F (u + 1) τ π then (1 : ℝ) else 0) ?_
  have hsum : (∑ τ : Partial n, W p τ * if ∃ π, Valid F (u + 1) τ π then (1 : ℝ) else 0) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Partial n => ∃ π, Valid F (u + 1) τ π), W p τ := by
    rw [Finset.sum_filter]
    simp [mul_ite]
  rw [hsum]
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv
    have : Finset.univ.filter (fun τ : Partial n => ∃ π, Valid F (u + 1) τ π) = ∅ :=
      Finset.filter_false_of_mem fun τ _ ⟨π, hπ⟩ => not_valid_of_width_zero hFw τ π hπ
    rw [this, Finset.sum_empty]
    exact pow_nonneg (by simp) _
  have hv₁ : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : p < 1 / 16 := by nlinarith
  have hc : 0 < (1 - p) / 2 := by linarith
  have key := sum_bad_le (u := u + 1) hFw h₀ h₁
  rw [← le_div_iff₀ (pow_pos hc _), ← mul_pow, ← div_pow] at key
  refine key.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_le_iff₀ hc]
  nlinarith [mul_nonneg (mul_nonneg h₀ (by linarith : (0 : ℝ) ≤ v)) (by linarith : 0 ≤ 1 - 2 * p)]

end TrulyConcurrentDebate
