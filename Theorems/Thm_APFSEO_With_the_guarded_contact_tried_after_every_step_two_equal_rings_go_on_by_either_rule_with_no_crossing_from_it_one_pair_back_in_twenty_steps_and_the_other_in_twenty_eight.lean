/-
name: APFSEO_With_the_guarded_contact_tried_after_every_step_two_equal_rings_go_on_by_either_rule_with_no_crossing_from_it_one_pair_back_in_twenty_steps_and_the_other_in_twenty_eight
title: With the guarded contact tried after every step, two equal rings go on by either rule with no crossing from it, one pair back in twenty steps and the other in twenty eight
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. silent_forever, same_rotation: the contact has nothing to do.
 2. return_period, two_periods, alternating: and both drives re-enter at the settled cuts.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleForBothRingsWithTheContactTriedAfterEachStep
import Theorems.Thm_APFSEO_Any_rule_of_the_present_state_can_be_run_on_both_rings_of_the_paid_service_and_two_equal_rings_under_a_rule_that_treats_them_alike_stay_equal
import Theorems.Thm_APFSEO_Another_rule_of_the_present_state_makes_the_same_quarter_turn_in_seven_steps_crossing_the_drive_twice_more_on_the_way_with_the_same_gates_changed_in_the_same_order
import Theorems.Thm_APFSEO_Two_settled_rings_have_the_same_drive_exactly_when_they_are_alike_or_half_a_turn_apart_so_a_common_drive_does_not_show_a_common_start
import Definitions.Def_APFSEO_ARuleRunOnBothRingsAndWhatIsThenPaid
import Definitions.Def_APFSEO_TheRuleThatCrossesTheDriveTwiceMoreInEachTurn
import Definitions.Def_APFSEO_EightChangesFromTwoOppositeStarts

set_option autoImplicit false

namespace RawOrbit

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open Balance365 (Policy control Future pair profile_iff universal)

open ContactStudy (checkedRoute)

open SharedOrigin (diagonal silent)

theorem silent_forever (f : St → St) (a : St) (n : ℕ) :
    (watched f)^[n] (diagonal a) = diagonal (f^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' f]
    exact silent _

theorem same_rotation (a : St) (ha : held a) (n : ℕ) :
    (watched CompletionStudy.tick)^[5*n] (diagonal a) = diagonal (knock^[n] a) ∧
    (watched detour)^[7*n] (diagonal a) = diagonal (knock^[n] a) := by
  rw [silent_forever,silent_forever,(complete_cycles a ha n).1,all_turns a ha n]
  exact ⟨rfl,rfl⟩

theorem return_period (f : St → St) (a : St) (ha : held a) (d : ℕ)
    (rest : ∀ n : ℕ, held (f^[n] a) ↔ n%d = 0)
    (returns : ∀ k : ℕ, f^[d*k] a = knock^[k] a) (n : ℕ) :
    (watched f)^[n] (diagonal a) = diagonal a ↔ d*4 ∣ n := by
  rw [silent_forever]
  constructor
  · intro e
    have back : f^[n] a = a := congrArg Prod.fst e
    have dv : d ∣ n := Nat.dvd_of_mod_eq_zero ((rest n).mp (by rw [back];exact ha))
    obtain ⟨k,rfl⟩ := dv
    rw [returns] at back
    have p : 4 ∣ k := Nat.dvd_of_mod_eq_zero ((SharedOrigin.exactly_mod a ha k 0).mp back)
    obtain ⟨j,rfl⟩ := p
    exact ⟨j,(Nat.mul_assoc _ _ _).symm⟩
  · rintro ⟨k,rfl⟩
    rw [Nat.mul_assoc,returns]
    have u : knock^[4*k] a = a :=
      (SharedOrigin.exactly_mod a ha (4*k) 0).mpr (by simp)
    rw [u]

theorem two_periods (a : St) (ha : held a) (n : ℕ) :
    ((watched CompletionStudy.tick)^[n] (diagonal a) = diagonal a ↔ 20 ∣ n) ∧
    ((watched detour)^[n] (diagonal a) = diagonal a ↔ 28 ∣ n) :=
  ⟨return_period _ a ha 5 (every_fifth a ha) (fun k => (complete_cycles a ha k).1) n,
   return_period _ a ha 7 (every_seventh a ha) (all_turns a ha) n⟩

/-- The original re-entry predicate holds at the common settled comparisons. -/
theorem alternating (a : St) (ha : held a) :
    ReEnters (fun n => ((watched detour)^[7*n] (diagonal a)).1.1) ∧
    ReEnters (fun n => ((watched CompletionStudy.tick)^[5*n] (diagonal a)).1.1) := by
  have h : ReEnters (fun n => (knock^[n] a).1) := by
    intro n
    change (knock^[n.succ] a).1 = value (Form.cross (normal (knock^[n] a).1))
    rw [Function.iterate_succ_apply']
    change (! (knock^[n] a).1) = _
    cases (knock^[n] a).1 <;> rfl
  have u : (fun n => ((watched detour)^[7*n] (diagonal a)).1.1) =
      (fun n => (knock^[n] a).1) := by
    funext n
    rw [(same_rotation a ha n).2];rfl
  have v : (fun n => ((watched CompletionStudy.tick)^[5*n] (diagonal a)).1.1) =
      (fun n => (knock^[n] a).1) := by
    funext n
    rw [(same_rotation a ha n).1];rfl
  rw [u,v]
  exact ⟨h,h⟩

end RawOrbit
