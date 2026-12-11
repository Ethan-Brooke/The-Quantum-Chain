/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_two_ways_on_the_grid_makings_across_places_and_record_free_words_one_to_one
title: Two ways on the grid: over the places and sides a making by one way can be at, the other way can gain at any place exactly what it could before, for any joint whatever; and a word that keeps no record is one to one
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_TheMarkOfThePair. This seat's
 Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair (pass 92),
 whose note listed both results here as not typed, and
 Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records (pass 88), whose theorems for one place are
 used. An earlier draft of pass 92, written against definitions that were then replaced, held
 statements of this kind; it does not compile against the definitions as filed, and what is here is
 proved afresh against them.
status: PROVED of a SUPPLIED world. The joint at each pair of places has the form the author ruled for
 one place (2026-11-20 00:55 HST); that two things at two places hold it is NOT RULED. No declared
 input is consumed. The eight declared forms are NOT checked of this world.
consumes_inputs: none.
statement:
 - (nothing_can_be_gained_where_nothing_is_held,
   what_is_left_after_a_gain_of_the_first_could_be_gained_before,
   what_is_left_after_a_gain_of_the_second_could_be_gained_before) what the rest uses.
 - (what_the_second_way_can_gain_at_a_place_after_a_making_by_the_first_anywhere,
   what_the_first_way_can_gain_at_a_place_after_a_making_by_the_second_anywhere) for any joint on the
   grid, tied or not: a side can be gained by one way at a place exactly when, for some place and side
   the other way can gain, it can be gained there after the other way has.
 - (a_making_by_one_way_anywhere_changes_nothing_over_its_branches_in_what_the_other_can_gain_next)
   the same of continuation classes.
 - (exchanging_the_ways_twice, a_record_of_the_rule_for_the_second_way_is_one_to_one,
   a_record_of_the_rule_for_the_first_way_is_one_to_one,
   a_fragment_that_keeps_no_record_is_one_to_one, a_word_that_keeps_no_record_is_one_to_one) a word
   that keeps no record sends different states to different states.
not claimed: anything about how often a side is gained (these are statements of what can be gained,
 not of rates); the eight declared forms; a mirror test on words. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper5.K2

namespace APFPaper6.TwoWaysGrid

/-! ### What the rest uses -/

theorem nothing_can_be_gained_where_nothing_is_held (s : Bool) :
    ¬ TwoWays.firstOpen s zeroJ ∧ ¬ TwoWays.secondOpen s zeroJ := by
  constructor
  · cases s <;> simp [TwoWays.firstOpen, zeroJ]
  · rintro (h | h) <;> exact TwoWays.no_side_is_open_where_nothing_is_held s h

/-- What the second way can gain after a gain of the first, it could gain before. -/
theorem what_is_left_after_a_gain_of_the_first_could_be_gained_before (t s : Bool)
    (J : TwoWays.Joint2) (h : TwoWays.secondOpen t (TwoWays.gainFirst s J)) :
    TwoWays.secondOpen t J := by
  cases s
  · rcases h with h | h
    · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)
    · exact Or.inr h
  · rcases h with h | h
    · exact Or.inl h
    · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)

/-- What the first way can gain after a gain of the second, it could gain before. -/
theorem what_is_left_after_a_gain_of_the_second_could_be_gained_before (s t : Bool)
    (J : TwoWays.Joint2) (h : TwoWays.firstOpen s (TwoWays.gainSecond t J)) :
    TwoWays.firstOpen s J := by
  have hz : MarkWorld.partOn t (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := by cases t <;> rfl
  cases s
  · intro e
    apply h
    show MarkWorld.partOn t J.2 = ⟨0, 0, 0, 0⟩
    rw [e, hz]
  · intro e
    apply h
    show MarkWorld.partOn t J.1 = ⟨0, 0, 0, 0⟩
    rw [e, hz]

/-! ### A making by one way, and what the other can gain at any place -/

/-- The second way can gain a side at a place exactly when, for some place and side the first way can
gain, the second can gain it there after the first way has. This holds of any joint on the grid. -/
theorem what_the_second_way_can_gain_at_a_place_after_a_making_by_the_first_anywhere (q : V3)
    (t : Bool) (Ψ : JField) :
    openSecondAt q t Ψ ↔
      ∃ (p : V3) (s : Bool), openFirstAt p s Ψ ∧ openSecondAt q t (madeFirstF p s Ψ) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨s, h1, h2⟩ :=
      (TwoWays.what_the_second_way_can_gain_after_a_gain_of_the_first t (Ψ p q)).mp h
    refine ⟨p, s, ⟨q, h1⟩, ⟨p, ?_⟩⟩
    show TwoWays.secondOpen t (if p = p then TwoWays.gainFirst s (Ψ p q) else zeroJ)
    rw [if_pos rfl]
    exact h2
  · rintro ⟨p, s, _, ⟨p', h⟩⟩
    have h' : TwoWays.secondOpen t (if p' = p then TwoWays.gainFirst s (Ψ p q) else zeroJ) := h
    by_cases e : p' = p
    · rw [if_pos e] at h'
      exact ⟨p, what_is_left_after_a_gain_of_the_first_could_be_gained_before t s _ h'⟩
    · rw [if_neg e] at h'
      exact absurd h' (nothing_can_be_gained_where_nothing_is_held t).2

/-- The same with the ways exchanged. -/
theorem what_the_first_way_can_gain_at_a_place_after_a_making_by_the_second_anywhere (p : V3)
    (s : Bool) (Ψ : JField) :
    openFirstAt p s Ψ ↔
      ∃ (q : V3) (t : Bool), openSecondAt q t Ψ ∧ openFirstAt p s (madeSecondF q t Ψ) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, h1, h2⟩ :=
      (TwoWays.what_the_first_way_can_gain_after_a_gain_of_the_second s (Ψ p q)).mp h
    refine ⟨q, t, ⟨p, h1⟩, ⟨q, ?_⟩⟩
    show TwoWays.firstOpen s (if q = q then TwoWays.gainSecond t (Ψ p q) else zeroJ)
    rw [if_pos rfl]
    exact h2
  · rintro ⟨q, t, _, ⟨q', h⟩⟩
    have h' : TwoWays.firstOpen s (if q' = q then TwoWays.gainSecond t (Ψ p q) else zeroJ) := h
    by_cases e : q' = q
    · rw [if_pos e] at h'
      exact ⟨q, what_is_left_after_a_gain_of_the_second_could_be_gained_before s t _ h'⟩
    · rw [if_neg e] at h'
      exact absurd h' (nothing_can_be_gained_where_nothing_is_held s).1

/-- The same of continuation classes: a gain by one way at a place is in the class exactly when, for
some place and side at which a gain by the other way is in the class, it is in the class after that
gain. -/
theorem a_making_by_one_way_anywhere_changes_nothing_over_its_branches_in_what_the_other_can_gain_next
    (C : NNReal) (c : Ctx) (x : St) (r : V3) (t : Bool) :
    (InClass C c x (gain c false r t) ↔
        ∃ (p : V3) (s : Bool), InClass C c x (gain c true p s) ∧
          InClass C c (made c true p s x) (gain c false r t)) ∧
      (InClass C c x (gain c true r t) ↔
        ∃ (q : V3) (s : Bool), InClass C c x (gain c false q s) ∧
          InClass C c (made c false q s x) (gain c true r t)) := by
  constructor
  · rw [a_gain_is_in_the_class_iff]
    constructor
    · rintro ⟨ho, hC⟩
      obtain ⟨p, s, h1, h2⟩ :=
        (what_the_second_way_can_gain_at_a_place_after_a_making_by_the_first_anywhere r t x.2).mp ho
      exact ⟨p, s, (a_gain_is_in_the_class_iff C c true p s x).mpr ⟨h1, hC⟩,
        (a_gain_is_in_the_class_iff C c false r t (made c true p s x)).mpr ⟨h2, hC⟩⟩
    · rintro ⟨p, s, h1, h2⟩
      have a := (a_gain_is_in_the_class_iff C c true p s x).mp h1
      have b := (a_gain_is_in_the_class_iff C c false r t (made c true p s x)).mp h2
      exact ⟨(what_the_second_way_can_gain_at_a_place_after_a_making_by_the_first_anywhere r t
        x.2).mpr ⟨p, s, a.1, b.1⟩, a.2⟩
  · rw [a_gain_is_in_the_class_iff]
    constructor
    · rintro ⟨ho, hC⟩
      obtain ⟨q, s, h1, h2⟩ :=
        (what_the_first_way_can_gain_at_a_place_after_a_making_by_the_second_anywhere r t x.2).mp ho
      exact ⟨q, s, (a_gain_is_in_the_class_iff C c false q s x).mpr ⟨h1, hC⟩,
        (a_gain_is_in_the_class_iff C c true r t (made c false q s x)).mpr ⟨h2, hC⟩⟩
    · rintro ⟨q, s, h1, h2⟩
      have a := (a_gain_is_in_the_class_iff C c false q s x).mp h1
      have b := (a_gain_is_in_the_class_iff C c true r t (made c false q s x)).mp h2
      exact ⟨(what_the_first_way_can_gain_at_a_place_after_a_making_by_the_second_anywhere r t
        x.2).mpr ⟨q, s, a.1, b.1⟩, a.2⟩

/-! ### A word that keeps no record is one to one -/

theorem exchanging_the_ways_twice (J : TwoWays.Joint2) : swapJ (swapJ J) = J := rfl

theorem a_record_of_the_rule_for_the_second_way_is_one_to_one (k : Fin 3) :
    Function.Injective (tickSecond k) := by
  intro Ψ Ψ' e
  funext p q
  have e1 : MarkGrid.tickField k (fun q' => (Ψ p q').1) =
      MarkGrid.tickField k (fun q' => (Ψ' p q').1) := by
    funext q0
    exact (Prod.mk.inj (congrFun (congrFun e p) q0)).1
  have e2 : MarkGrid.tickField k (fun q' => (Ψ p q').2) =
      MarkGrid.tickField k (fun q' => (Ψ' p q').2) := by
    funext q0
    exact (Prod.mk.inj (congrFun (congrFun e p) q0)).2
  have f1 : (Ψ p q).1 = (Ψ' p q).1 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e1) q
  have f2 : (Ψ p q).2 = (Ψ' p q).2 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e2) q
  exact Prod.ext f1 f2

theorem a_record_of_the_rule_for_the_first_way_is_one_to_one (k : Fin 3) :
    Function.Injective (tickFirst k) := by
  intro Ψ Ψ' e
  funext p q
  have key : ∀ p0 : V3,
      (MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).1) p0,
        MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).2) p0) =
      (MarkGrid.tickField k (fun p' => (swapJ (Ψ' p' q)).1) p0,
        MarkGrid.tickField k (fun p' => (swapJ (Ψ' p' q)).2) p0) := by
    intro p0
    have h := congrArg swapJ (congrFun (congrFun e p0) q)
    exact h
  have e1 : MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).1) =
      MarkGrid.tickField k (fun p' => (swapJ (Ψ' p' q)).1) := by
    funext p0
    exact (Prod.mk.inj (key p0)).1
  have e2 : MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).2) =
      MarkGrid.tickField k (fun p' => (swapJ (Ψ' p' q)).2) := by
    funext p0
    exact (Prod.mk.inj (key p0)).2
  have f1 : (swapJ (Ψ p q)).1 = (swapJ (Ψ' p q)).1 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e1) p
  have f2 : (swapJ (Ψ p q)).2 = (swapJ (Ψ' p q)).2 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e2) p
  have f : swapJ (Ψ p q) = swapJ (Ψ' p q) := Prod.ext f1 f2
  have g := congrArg swapJ f
  exact g

/-- A fragment that keeps no record sends different states to different states. -/
theorem a_fragment_that_keeps_no_record_is_one_to_one {h k : Ctx} (f : Fr h k) (hf : kf f = ∅)
    (x x' : St) (e : act f x = act f x') : x = x' := by
  cases f with
  | rd w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | mk w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | tick1 =>
      have e' : ((x.1, tickFirst _ x.2) : St) = (x'.1, tickFirst _ x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (a_record_of_the_rule_for_the_first_way_is_one_to_one _ (Prod.mk.inj e').2)
  | tick2 =>
      have e' : ((x.1, tickSecond _ x.2) : St) = (x'.1, tickSecond _ x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (a_record_of_the_rule_for_the_second_way_is_one_to_one _ (Prod.mk.inj e').2)

/-- A word that keeps no record sends different states to different states. -/
theorem a_word_that_keeps_no_record_is_one_to_one (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x x' y : St, Executes step W x y → Executes step W x' y → x = x'
  | _, _, Word.nil _, _, x, x', y, h, h' => by
      have e : x = y := h
      have e' : x' = y := h'
      rw [e, e']
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, x', y, h, h' => by
      obtain ⟨y1, hy1, hrest⟩ := h
      obtain ⟨y1', hy1', hrest'⟩ := h'
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih : y1 = y1' := a_word_that_keeps_no_record_is_one_to_one k w hw y1 y1' y hrest hrest'
      have e1 : y1 = act f x := hy1.2
      have e1' : y1' = act f x' := hy1'.2
      exact a_fragment_that_keeps_no_record_is_one_to_one f hf x x' (by rw [← e1, ← e1', ih])

end APFPaper6.TwoWaysGrid
