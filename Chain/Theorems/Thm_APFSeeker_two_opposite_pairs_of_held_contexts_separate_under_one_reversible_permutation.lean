/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_two_opposite_pairs_of_held_contexts_separate_under_one_reversible_permutation
title: One reversible additive permutation separates equal numbers on two held families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: One reversible additive permutation separates equal numbers on two held families. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs
import Theorems.Thm_APFBuilder_where_every_step_acts_on_a_tally_through_its_number_the_family_ends_need_no_call_7_every_hold_and_the_mirror_do_so_and_calling_is_not_the_route

set_option autoImplicit false

namespace Seeker.Fiber220

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings Seeker.Held094
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)

open APFOriented APFSib.GaussianFromOM

theorem cellHeld (x y : Bool) : held (cell x y) := by
  cases x <;> cases y <;> unfold held <;> funext i <;> fin_cases i <;> rfl

theorem outputs (x y : Bool) : (cell x y).2 3 = x ∧ (cell x y).2 7 = y := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

theorem swappable : Function.Involutive swap := by
  rintro ⟨i,x,y⟩
  fin_cases i <;> cases x <;> cases y <;> rfl

theorem reversible : Function.Involutive action := by
  intro t
  funext w
  exact congrArg t (swappable w)

theorem additive (t u : WayN 2 → ℤ) : action (t + u) = action t + action u := rfl

theorem firstWays (a x : Bool) (v : Bool × Bool) :
    waysN (context89 (mem a x)) (0, v) =
      if x = v.1 ∧ (if a then x else !x) = v.2 then 1 else 0 := by
  rcases v with ⟨y,z⟩
  cases a <;> cases x <;> cases y <;> cases z <;> rfl

theorem secondWays (a x : Bool) (v : Bool × Bool) :
    waysN (context89 (mem a x)) (1, v) =
      if false = v.1 ∧ false = v.2 then 1 else 0 := by
  rcases v with ⟨y,z⟩
  cases y <;> cases z <;> rfl

theorem before (a : Bool) (x y : Bool) :
    tallyN (pair a) (0,x,y) = if (x == y) = a then 1 else 0 := by
  simp only [tallyN, pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Pi.add_apply, firstWays]
  cases a <;> cases x <;> cases y <;> decide

theorem reference (a : Bool) (v : Bool × Bool) :
    tallyN (pair a) (1,v) = tallyN (pair true) (1,v) := by
  simp only [tallyN, pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Pi.add_apply, secondWays]

theorem oneNumber : numN (tallyN (pair true)) = numN (tallyN (pair false)) := by
  rw [two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity]
  funext ⟨i,x,y⟩
  fin_cases i
  · change tallyN (pair true) (0,x,y) - tallyN (pair true) (0,!x,!y) =
      tallyN (pair false) (0,x,y) - tallyN (pair false) (0,!x,!y)
    simp only [before]
    cases x <;> cases y <;> decide
  · change tallyN (pair true) (1,x,y) - tallyN (pair true) (1,!x,!y) =
      tallyN (pair false) (1,x,y) - tallyN (pair false) (1,!x,!y)
    rw [reference false, reference false]

theorem after (a x y : Bool) :
    action (tallyN (pair a)) (0,x,y) = if y = a then 1 else 0 := by
  cases x
  · change tallyN (pair a) (0,false,!y) = _
    rw [before]
    cases a <;> cases y <;> decide
  · change tallyN (pair a) (0,true,y) = _
    rw [before]
    cases a <;> cases y <;> decide

theorem splits : numN (action (tallyN (pair true))) ≠ numN (action (tallyN (pair false))) := by
  intro h
  have e := congrFun
    ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).mp h)
    (0,false,false)
  change action _ (0,false,false) - action _ (0,true,true) =
    action _ (0,false,false) - action _ (0,true,true) at e
  simp [after] at e

end Seeker.Fiber220
