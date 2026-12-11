/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_a_turn_is_unseen_by_every_distinction_yet_exchanges_which_makings_can_run_at_its_place_and_every_record_the_grid_keeps_is_at_one_place_so_no_link_runs_between_places
title: The two open items of pass 228. A turn of a way is unseen by every distinction yet exchanges which makings can run at its place, so it does not keep what can follow, only what can follow with those makings exchanged; and every record the grid keeps is at the one place of the fragment that keeps it, so no link runs between two places though a joint between two places can be held
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:49 Pacific (see Def_APFOne_TheMakingsATurnExchangesAndThePlaceOfAGridRecord).
 A direction. No ruling. Def_APFPaper6_TheTieAsAWord (Fr, runs, act, kf). Def_APFPaper6_TwoWaysOnTheGrid
 (openFirstAt, openSecondAt) and Def_APFPaper6_TheMarkOfThePair (openPairAt, onlyAtJ).
 Thm_APFOne_no_distinction_of_the_one_world_sees_a_turn_of_a_way_so_the_ledgers_tie_against_the_joints_mark_is_a_link_held_where_the_tie_is_recorded_and_turned_by_each_way.
status: Every statement is about the SUPPLIED one world and its grid. Nothing is derived from the inputs.
 Statement 1 is at the level of what can run next, fragment by fragment; that the turn together with the
 exchange of the records it touches carries whole continuation classes into each other is not typed.
statement: in words.
 1. After a turn of a way at a place, a fragment can run exactly when, with the makings of that way and of
    the tie at that place exchanged, it could run before.
 2. At the occupant the making of the tie opposed can run and alike cannot; with the first way turned, the
    other way round; and every distinction reads the two states alike.
 3. Every record a grid fragment keeps is at the one place the fragment acts at; a tick keeps none.
 4. The tie's record names one place.
 5. A joint tying the first way at one place to the second at another can be held, opposed only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFOne_TheMakingsATurnExchangesAndThePlaceOfAGridRecord
import Theorems.Thm_APFOne_no_distinction_of_the_one_world_sees_a_turn_of_a_way_so_the_ledgers_tie_against_the_joints_mark_is_a_link_held_where_the_tie_is_recorded_and_turned_by_each_way

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TheLink

theorem open_first_after_turning_the_first_way (p p' : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openFirstAt p' s
        (fun a b => if a = p then APFOne.TheRing.turnFirst (Ψ a b) else Ψ a b) ↔
      APFPaper6.TwoWaysGrid.openFirstAt p' (if p' = p then !s else s) Ψ := by
  unfold APFPaper6.TwoWaysGrid.openFirstAt
  by_cases h : p' = p
  · simp only [h, if_true]
    exact exists_congr fun q =>
      (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s _).1
  · simp only [h, if_false]

theorem open_second_after_turning_the_first_way (p q : V3) (t : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openSecondAt q t
        (fun a b => if a = p then APFOne.TheRing.turnFirst (Ψ a b) else Ψ a b) ↔
      APFPaper6.TwoWaysGrid.openSecondAt q t Ψ := by
  unfold APFPaper6.TwoWaysGrid.openSecondAt
  refine exists_congr fun a => ?_
  by_cases h : a = p
  · simp only [h, if_true]
    exact (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others t _).2.1
  · simp only [h, if_false]

theorem open_first_after_turning_the_second_way (p p' : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openFirstAt p' s
        (fun a b => if b = p then APFOne.TheRing.turnSecond (Ψ a b) else Ψ a b) ↔
      APFPaper6.TwoWaysGrid.openFirstAt p' s Ψ := by
  unfold APFPaper6.TwoWaysGrid.openFirstAt
  refine exists_congr fun b => ?_
  by_cases h : b = p
  · simp only [h, if_true]
    exact (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s _).2.2.2
  · simp only [h, if_false]

theorem open_second_after_turning_the_second_way (p q : V3) (t : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openSecondAt q t
        (fun a b => if b = p then APFOne.TheRing.turnSecond (Ψ a b) else Ψ a b) ↔
      APFPaper6.TwoWaysGrid.openSecondAt q (if q = p then !t else t) Ψ := by
  unfold APFPaper6.TwoWaysGrid.openSecondAt
  by_cases h : q = p
  · simp only [h, if_true]
    exact exists_congr fun a =>
      (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others t _).2.2.1
  · simp only [h, if_false]

/-- 1. After a turn of a way at a place, a fragment can run exactly when, with the makings of that way
and of the tie at that place exchanged, it could run before. -/
theorem after_a_turn_a_fragment_runs_exactly_when_it_ran_before_with_the_makings_at_its_place_exchanged
    {G : Ctx} (w : Bool) (p : V3) (x : St G) {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) :
    APFPaper6.TiedGrid.runs f (turnWayAt w p x).1 ↔ APFPaper6.TiedGrid.runs (exchangeAt w p f) x.1 := by
  cases f with
  | rd w' p' s => exact Iff.rfl
  | rdPair p' u => exact Iff.rfl
  | tick1 => exact Iff.rfl
  | tick2 => exact Iff.rfl
  | mk w' p' s =>
    show APFPaper6.TwoWaysGrid.openAt w' p' s (turnWayAt w p x).1.2 ↔
      APFPaper6.TwoWaysGrid.openAt w' p' (if w' = w ∧ p' = p then !s else s) x.1.2
    cases w <;> cases w'
    · simp only [turnWayAt, Bool.false_eq_true, if_false, APFPaper6.TwoWaysGrid.openAt, true_and]
      exact open_second_after_turning_the_second_way p p' s x.1.2
    · simp only [turnWayAt, Bool.false_eq_true, if_false, APFPaper6.TwoWaysGrid.openAt,
        Bool.true_eq_false, false_and]
      exact open_first_after_turning_the_second_way p p' s x.1.2
    · simp only [turnWayAt, if_true, APFPaper6.TwoWaysGrid.openAt, Bool.false_eq_true, false_and,
        if_false]
      exact open_second_after_turning_the_first_way p p' s x.1.2
    · simp only [turnWayAt, if_true, APFPaper6.TwoWaysGrid.openAt, true_and]
      exact open_first_after_turning_the_first_way p p' s x.1.2
  | mkPair p' u =>
    show APFPaper6.TwoWaysGrid.pairOpen u ((turnWayAt w p x).1.2 p' p') ↔
      APFPaper6.TwoWaysGrid.pairOpen (if p' = p then !u else u) (x.1.2 p' p')
    by_cases hp : p' = p
    · subst hp
      have := a_turn_of_either_way_exchanges_the_sides_of_the_joints_mark_at_its_place w u p' x
      simpa [jointAt] using this
    · cases w <;> simp [turnWayAt, hp]

/-- 2. At the occupant the making of the tie opposed can run and alike cannot; with the first way turned,
the other way round; and every distinction reads the two states alike. -/
theorem at_the_occupant_a_turn_changes_which_making_of_the_tie_can_run_though_no_distinction_sees_it
    (p0 : V3) (c : APFPaper6.TiedGrid.Ctx) :
    (APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 false) (occ p0).1 ∧
        ¬ APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 true) (occ p0).1) ∧
      (APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 true) (turnWayAt true p0 (occ p0)).1 ∧
        ¬ APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 false) (turnWayAt true p0 (occ p0)).1) ∧
      ∀ (D : Dist gOne), D.val (turnWayAt true p0 (occ p0)) = D.val (occ p0) := by
  obtain ⟨h1, h2, -, -⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  have hj : (occ p0).1.2 p0 p0 = APFPaper6.TwoWays.singlet :=
    APFOne.ByTheTie.the_joint_at_the_tie_is_the_antisymmetric_joint p0
  have r : ∀ u, APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 u) (occ p0).1 ↔
      APFPaper6.TwoWaysGrid.pairOpen u APFPaper6.TwoWays.singlet := fun u => by
    show APFPaper6.TwoWaysGrid.pairOpen u ((occ p0).1.2 p0 p0) ↔ _
    rw [hj]
  have t : ∀ u, APFPaper6.TiedGrid.runs (APFPaper6.TiedGrid.Fr.mkPair c p0 u) (turnWayAt true p0 (occ p0)).1 ↔
      APFPaper6.TwoWaysGrid.pairOpen (!u) APFPaper6.TwoWays.singlet := fun u => by
    rw [after_a_turn_a_fragment_runs_exactly_when_it_ran_before_with_the_makings_at_its_place_exchanged]
    show APFPaper6.TwoWaysGrid.pairOpen (if p0 = p0 then !u else u) ((occ p0).1.2 p0 p0) ↔ _
    rw [if_pos rfl, hj]
  refine ⟨⟨(r false).2 h2, fun h => h1 ((r true).1 h)⟩, ⟨(t true).2 h2, fun h => h1 ((t false).1 h)⟩,
    fun D => no_distinction_of_the_one_world_sees_a_turn_of_a_way gOne D true p0 (occ p0)⟩

/-- 3. Every record a grid fragment keeps is at the one place the fragment acts at; a tick keeps none. -/
theorem every_record_a_grid_fragment_keeps_is_at_the_place_it_acts_at {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (r : APFPaper6.TiedGrid.Rc) (hr : r ∈ APFPaper6.TiedGrid.kf f) :
    some (placeOfRec r) = placeOfFr f := by
  cases f <;> simp [APFPaper6.TiedGrid.kf] at hr <;> subst hr <;> rfl

/-- 4. The tie's record names one place. -/
theorem the_ties_record_names_one_place (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool) :
    placeOfRec (APFPaper6.TiedGrid.pairRec c p u) = p := rfl

/-- 5. A joint tying the first way at one place to the second at another can be held, opposed only. -/
theorem a_joint_between_two_places_can_be_held_opposed_only (p q : V3) :
    APFPaper6.TwoWaysGrid.pairOpen false (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.singlet p q) ∧
      ¬ APFPaper6.TwoWaysGrid.pairOpen true
        (APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.singlet p q) := by
  obtain ⟨h1, h2, -, -⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  have e : APFPaper6.TwoWaysGrid.onlyAtJ p q APFPaper6.TwoWays.singlet p q = APFPaper6.TwoWays.singlet := by
    simp [APFPaper6.TwoWaysGrid.onlyAtJ]
  rw [e]
  exact ⟨h2, h1⟩

end APFOne.TheLink
