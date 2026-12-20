module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.KrullDimension
public import TrulyConcurrentDebate.Basic

/-!
# Finite causal orders

The owner-labelled finite partial orders underlying Definition 2.1, with rank, stage and height,
the operation of adding waits, and the round orders of Proposition A.1.
-/

@[expose] public section

namespace TrulyConcurrentDebate

/-- The report events of a debate. They form a finite partially ordered set, and each event `e`
has an owner `o(e)`. Two incomparable events are concurrent. -/
structure LabelledOrder where
  /-- The set `D` of report events. -/
  Event : Type
  [finite : Finite Event]
  [order : PartialOrder Event]
  /-- The owner `o(e)`. -/
  owner : Event → Advocate

namespace LabelledOrder

attribute [instance] finite order

instance : CoeSort LabelledOrder Type := ⟨Event⟩

variable (O : LabelledOrder)

/-- The causal past `U_e = {d ∈ D : d < e}`, which is strict. -/
abbrev past (e : O) : Set O := Set.Iio e

/-- The rank of an event is the number of events on a longest chain ending there
(`rank_isGreatest`). Mathlib's `Order.height` counts the steps of such a chain. -/
noncomputable def rank (e : O) : ℕ := (Order.height e).toNat + 1

/-- Events of rank `j` constitute stage `j`. -/
def stage (j : ℕ) : Set O := {e | O.rank e = j}

/-- The height of `D`, equivalently the depth of the debate, is the maximum rank. It is zero
if there are no events. -/
noncomputable def height : ℕ := ⨆ e : O, O.rank e

variable {O}

theorem height_ne_top (e : O) : Order.height e ≠ ⊤ := by
  have := Fintype.ofFinite O
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card O)) (Order.height_le fun s _ => ?_)
  have := Fintype.card_le_of_injective s.toFun s.strictMono.injective
  rw [Fintype.card_fin] at this
  exact_mod_cast (Nat.le_succ _).trans this

theorem coe_rank (e : O) : (O.rank e : ℕ∞) = Order.height e + 1 := by
  rw [rank, Nat.cast_add, Nat.cast_one, ENat.natCast_toNat (height_ne_top e)]

/-- "The rank of an event is the number of events on a longest chain ending there."
A chain with `s.length` steps has `s.length + 1` events. -/
theorem rank_isGreatest (e : O) :
    IsGreatest {n | ∃ s : LTSeries O, s.last = e ∧ n = s.length + 1} (O.rank e) := by
  have h := (ENat.natCast_toNat (height_ne_top e)).symm
  constructor
  · obtain ⟨s, hs, hl⟩ := Order.exists_series_of_height_eq_coe e h
    exact ⟨s, hs, by rw [rank, hl]⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := Order.length_le_height hs.le
    rw [h, Nat.cast_le] at this
    exact Nat.succ_le_succ this

theorem rank_pos (e : O) : 0 < O.rank e := Nat.succ_pos _

/-- Rank is one more than the largest rank in the causal past. -/
theorem rank_le_succ_iff {e : O} {n : ℕ} : O.rank e ≤ n + 1 ↔ ∀ d < e, O.rank d ≤ n := by
  have h : O.rank e ≤ n + 1 ↔ Order.height e ≤ n := by
    rw [← Nat.cast_le (α := ℕ∞), coe_rank, Nat.cast_add, Nat.cast_one]
    exact ENat.add_le_add_iff_right ENat.one_ne_top
  rw [h, Order.height_le_coe_iff]
  refine forall₂_congr fun d _ => ?_
  rw [← Nat.cast_le (α := ℕ∞), coe_rank, Order.add_one_le_iff_of_not_isMax]
  exact fun hm => height_ne_top d (isMax_iff_eq_top.mp hm)

theorem rank_strictMono {d e : O} (h : d < e) : O.rank d < O.rank e := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (rank_pos e).ne'
  exact hn ▸ Nat.lt_succ_of_le (rank_le_succ_iff.mp hn.le d h)

theorem rank_le_height (e : O) : O.rank e ≤ O.height :=
  le_ciSup (Set.finite_range O.rank).bddAbove e

theorem height_le_iff {n : ℕ} : O.height ≤ n ↔ ∀ e : O, O.rank e ≤ n := by
  refine ⟨fun h e => (rank_le_height e).trans h, fun h => ?_⟩
  rcases isEmpty_or_nonempty O with _ | _
  · simp [height]
  · exact ciSup_le h

/-- The maximum defining the height is attained when there is an event. -/
theorem exists_rank_eq_height [Nonempty O] : ∃ e : O, O.rank e = O.height := by
  obtain ⟨e, he⟩ := Finite.exists_max O.rank
  exact ⟨e, le_antisymm (rank_le_height e) (height_le_iff.mpr he)⟩

/-- A map that carries the causal past of every event onto the causal past of its image preserves
rank. -/
theorem rank_map {O O' : LabelledOrder} (φ : O → O')
    (h : ∀ e d', d' < φ e ↔ ∃ d < e, φ d = d') (e : O) : O'.rank (φ e) = O.rank e := by
  induction hn : O.rank e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    subst hn
    refine eq_of_forall_ge_iff fun c => ?_
    cases c with
    | zero => exact iff_of_false (rank_pos _).not_ge (rank_pos _).not_ge
    | succ c =>
      rw [rank_le_succ_iff, rank_le_succ_iff]
      constructor
      · intro H d hd
        rw [← ih _ (rank_strictMono hd) d rfl]
        exact H _ ((h _ _).mpr ⟨d, hd, rfl⟩)
      · intro H d' hd'
        obtain ⟨d, hd, rfl⟩ := (h _ _).mp hd'
        rw [ih _ (rank_strictMono hd) d rfl]
        exact H d hd

/-! ### Adding waits -/

variable (O) in
/-- An order `D'` that extends the order of `D` on the same events, as in Proposition 2.5.

Both orders live on the same type of events, so `extends_lt` names them explicitly. -/
structure Waits where
  /-- The extended order `D'`. -/
  order : PartialOrder O.Event
  /-- Every causal dependence of `D` remains one in `D'`. -/
  extends_lt : ∀ ⦃d e : O.Event⦄, O.order.lt d e → order.lt d e

variable (O) in
/-- The events of `D` with the extended order and the same owners. This is not reducible, so that
`<` on `O.wait w` is always the extended order (`wait_lt_iff`). -/
def wait (w : O.Waits) : LabelledOrder where
  Event := O.Event
  order := w.order
  owner := O.owner

/-- The order on `O.wait w` is the extended one. -/
theorem wait_lt_iff (w : O.Waits) {d e : O.wait w} : d < e ↔ w.order.lt d e := Iff.rfl

variable (O) in
/-- "Each rank may wait for all earlier ranks." -/
def Waits.earlierRanks : O.Waits where
  order :=
    { le := fun d e => d = e ∨ O.rank d < O.rank e
      lt := fun d e => O.rank d < O.rank e
      le_refl := fun _ => .inl rfl
      le_trans := by
        rintro a b c (rfl | h) (rfl | h')
        exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
      lt_iff_le_not_ge := fun a b => by
        constructor
        · exact fun h => ⟨.inr h, by rintro (rfl | h'); exacts [h.false, h.asymm h']⟩
        · rintro ⟨rfl | h, h'⟩
          exacts [(h' (.inl rfl)).elim, h]
      le_antisymm := by
        rintro a b (h | h) (h' | h')
        exacts [h, h, h'.symm, (h.asymm h').elim] }
  extends_lt _ _ := rank_strictMono

theorem wait_earlierRanks_lt_iff {d e : O.wait (.earlierRanks O)} :
    d < e ↔ O.rank d < O.rank e := Iff.rfl

/-- Waiting for all earlier ranks does not change any rank. -/
theorem rank_wait_earlierRanks (e : O) : (O.wait (.earlierRanks O)).rank e = O.rank e := by
  induction h : O.rank e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    subst h
    apply le_antisymm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (rank_pos e).ne'
      rw [hk]
      refine rank_le_succ_iff.mpr fun d hd => ?_
      have hd' : O.rank d < O.rank e := hd
      rw [ih _ hd' d rfl]
      omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
        (rank_pos (O := O.wait (.earlierRanks O)) e).ne'
      rw [hj]
      refine rank_le_succ_iff.mpr fun d hd => ?_
      have hd' : O.rank d < O.rank e := rank_strictMono hd
      rw [← ih _ hd' d rfl]
      exact rank_le_succ_iff.mp hj.le d (wait_earlierRanks_lt_iff.mpr hd')

/-- Waiting for all earlier ranks does not change the height. -/
theorem height_wait_earlierRanks : (O.wait (.earlierRanks O)).height = O.height :=
  iSup_congr fun e => rank_wait_earlierRanks (O := O) e

end LabelledOrder

/-! ### Round orders (Appendix A) -/

section RoundOrder

variable {E : Type*} [PartialOrder E]

/-- A map `r` to a chain with `e < d` exactly when `r(e) < r(d)`. Its values number rounds. -/
def IsRoundMap {C : Type*} [LinearOrder C] (r : E → C) : Prop :=
  ∀ e d, e < d ↔ r e < r d

variable (E) in
/-- An order is a *round order* if it has a round map to a finite chain. -/
def IsRoundOrder : Prop := ∃ (n : ℕ) (r : E → Fin n), IsRoundMap r

/-- The relation `e ∼ d`, meaning that neither `e < d` nor `d < e`. -/
def Concurrent (e d : E) : Prop := ¬e < d ∧ ¬d < e

theorem IsRoundMap.concurrent_iff {C : Type*} [LinearOrder C] {r : E → C} (hr : IsRoundMap r)
    {e d : E} : Concurrent e d ↔ r e = r d := by
  rw [Concurrent, hr, hr, not_lt, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- **Proposition A.1**, first part. A finite order is a round order if and only if concurrency
is transitive. -/
theorem isRoundOrder_iff [Finite E] :
    IsRoundOrder E ↔ ∀ a b c : E, Concurrent a b → Concurrent b c → Concurrent a c := by
  constructor
  · rintro ⟨n, r, hr⟩ a b c
    simp only [hr.concurrent_iff]
    exact Eq.trans
  · intro h
    have := Fintype.ofFinite E
    classical
    -- The class of `e` in the paper's proof is numbered by the size of the past of `e`.
    let r (e : E) : ℕ := (Finset.univ.filter (· < e)).card
    have hle (e : E) : r e < Fintype.card E + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hlt {e d : E} (hed : e < d) : r e < r d := by
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.trans hed
      · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hed⟩)
        exact (Finset.mem_filter.mp this).2.false
    have hsub {e d x : E} (hc : Concurrent e d) (hx : x < e) : x < d := by
      by_contra hxd
      by_cases hdx : d < x
      · exact hc.2 (hdx.trans hx)
      · exact (h x d e ⟨hxd, hdx⟩ ⟨hc.2, hc.1⟩).1 hx
    have heq {e d : E} (hc : Concurrent e d) : r e = r d := by
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ⟨hsub hc, hsub ⟨hc.2, hc.1⟩⟩)
    refine ⟨Fintype.card E + 1, fun e => ⟨r e, hle e⟩, fun e d => ⟨fun hed => hlt hed, ?_⟩⟩
    intro hr
    by_contra hed
    by_cases hde : d < e
    · exact (hlt hde).asymm hr
    · exact (Fin.lt_def.mp hr).ne (heq ⟨hed, hde⟩)

/-- **Proposition A.1**, second part. The nonempty rounds are unique up to order-preserving
renumbering. Surjectivity says that every round is nonempty. -/
theorem IsRoundMap.existsUnique_orderIso {C C' : Type*} [LinearOrder C] [LinearOrder C']
    {r : E → C} {r' : E → C'} (hr : IsRoundMap r) (hr' : IsRoundMap r')
    (hs : Function.Surjective r) (hs' : Function.Surjective r') :
    ∃! φ : C ≃o C', ∀ e, φ (r e) = r' e := by
  have key {e d : E} (h : r e = r d) : r' e = r' d :=
    hr'.concurrent_iff.mp (hr.concurrent_iff.mpr h)
  let f : C → C' := fun c => r' (Function.surjInv hs c)
  have hf (e : E) : f (r e) = r' e := key (Function.surjInv_eq hs (r e))
  have hmono : StrictMono f := by
    intro c c' hc
    rw [← Function.surjInv_eq hs c, ← Function.surjInv_eq hs c'] at hc
    exact (hr' _ _).mp ((hr _ _).mpr hc)
  have hsurj : Function.Surjective f := fun c' => by
    obtain ⟨e, rfl⟩ := hs' c'
    exact ⟨r e, hf e⟩
  refine ⟨hmono.orderIsoOfSurjective f hsurj, hf, fun ψ hψ => ?_⟩
  ext c
  obtain ⟨e, rfl⟩ := hs c
  exact (hψ e).trans (hf e).symm

/-- "With any number of disjoint exchanges an earliest opening becomes visible at every reply in
a public schedule." For two exchanges this is the remark after Proposition 2.5. The exchanges are
`opening i < reply i`, and the public schedule is any round order containing them. -/
theorem IsRoundOrder.exists_opening_visible (h : IsRoundOrder E) {ι : Type*} [Finite ι]
    [Nonempty ι] (opening reply : ι → E) (hlt : ∀ i, opening i < reply i) :
    ∃ i, ∀ j, opening i < reply j := by
  obtain ⟨n, r, hr⟩ := h
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => r (opening i)
  exact ⟨i, fun j => (hr _ _).mpr ((hi j).trans_lt ((hr _ _).mp (hlt j)))⟩

/-- Two disjoint exchanges `a < a'` and `b < b'` do not form a round order, since
`a ∼ b ∼ a'` but `a < a'`. -/
theorem not_isRoundOrder_of_concurrent [Finite E] {a a' b : E} (h : a < a')
    (hab : Concurrent a b) (hba' : Concurrent b a') : ¬IsRoundOrder E :=
  fun hr => (isRoundOrder_iff.mp hr a b a' hab hba').1 h

/-- Waiting for all earlier ranks gives a round order. -/
theorem LabelledOrder.isRoundOrder_wait_earlierRanks (O : LabelledOrder) :
    IsRoundOrder (O.wait (.earlierRanks O)) :=
  ⟨O.height + 1, fun e => ⟨O.rank e, Nat.lt_succ_of_le (rank_le_height (O := O) e)⟩,
    fun _ _ => Iff.rfl⟩

end RoundOrder

end TrulyConcurrentDebate
