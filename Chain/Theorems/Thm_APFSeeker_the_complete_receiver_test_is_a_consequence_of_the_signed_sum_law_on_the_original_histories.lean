/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_complete_receiver_test_is_a_consequence_of_the_signed_sum_law_on_the_original_histories
title: The two native execution conditions apply to every field with the specified incoming slice and to all three original trials
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: The two native execution conditions apply to every field with the specified incoming slice and to all three original trials. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_balanced_splits_give_one_whole_room_and_the_other_answer_has_a_distinct_continuation
import Theorems.Thm_APFSeeker_the_joint_making_creates_a_field_that_cannot_be_a_product_of_two_single_fields
import Theorems.Thm_APFSeeker_the_hub_reads_the_signed_sum_for_every_pair_of_integer_inputs_in_the_two_incoming_positions

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

theorem collectOf (x : Room) :
    Executes step combine x
      (updated x midKey (sendBack (madePairF middle false (bring x.1.2)))) ↔
    gainPair false (bring x.1.2 middle middle) ≠ zeroJ := by
  let u : St jointClock := ((x.1.1,bring x.1.2),x.2)
  let v : St jointClock := ((Function.update x.1.1 midKey true,
    madePairF middle false (bring x.1.2)),x.2)
  have firstRun : Executes step lineIn x u :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  constructor
  · intro e
    obtain ⟨p,h,r⟩ := (executes_append step lineIn _ _ _).mp e
    have q := (Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ firstRun)
    subst p
    obtain ⟨_,⟨run,_⟩,_⟩ := r
    exact run
  · intro k
    have bit : Function.update x.1.1 midKey true midKey = true := Function.update_self ..
    have mid : Executes step jointWrite u v := ⟨v,⟨k,rfl⟩,v,⟨bit,rfl⟩,rfl⟩
    exact (executes_append step lineIn _ _ _).mpr ⟨_,firstRun,
      (executes_append step jointWrite lineOut _ _).mpr ⟨_,mid,
        _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

theorem anyResult (x : Room) :
    (∃ y, Executes step combine x y) ↔
    gainPair false (bring x.1.2 middle middle) ≠ zeroJ := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨p,h,r⟩ := (executes_append step lineIn _ _ _).mp e
    let u : St jointClock := ((x.1.1,bring x.1.2),x.2)
    have firstRun : Executes step lineIn x u :=
      ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
    have q := (Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ firstRun)
    subst p
    obtain ⟨_,⟨run,_⟩,_⟩ := r
    exact run
  · intro e; exact ⟨_,(collectOf x).mpr e⟩

theorem detectOf (x : Room) :
    (∃ y, Executes step detect x y) ↔ gainPair true (x.1.2 hub hub) ≠ zeroJ := by
  constructor
  · rintro ⟨_,_,⟨run,_⟩,_⟩
    exact run
  · intro h
    have bit : Function.update x.1.1 outKey true outKey = true := Function.update_self ..
    exact ⟨updated x outKey (madePairF hub true x.1.2),_,⟨h,rfl⟩,_,⟨bit,rfl⟩,rfl⟩

theorem runsOn (x : Room) (a b : ℤ)
    (h : ∀ p, tickSecond 1 x.1.2 p middle =
      onlyAtJ hub middle (⟨0,a,b,0⟩,Joint203.blank) p middle) :
    ((∃ y, Executes step combine x y) ↔ a ≠ 0 ∨ b ≠ 0) ∧
    ((∃ z, Executes step (combine.append detect) x z) ↔ a+b ≠ 0) := by
  obtain ⟨i,j⟩ := twoGuards x.1.2 a b h
  refine ⟨(anyResult x).trans i,?_⟩
  let y := updated x midKey (sendBack (madePairF middle false (bring x.1.2)))
  have endTest : (∃ z, Executes step detect y z) ↔ a+b ≠ 0 := (detectOf y).trans j
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨t,g,k⟩ := (executes_append step _ _ _ _).mp e
    have f := (collectOf x).mpr ((anyResult x).mp ⟨t,g⟩)
    have q : t = y := (Seeker.Pair083.reached83 _ g).symm.trans (Seeker.Pair083.reached83 _ f)
    subst t
    exact endTest.mp ⟨z,k⟩
  · intro ne
    have f : Executes step combine x y := (collectOf x).mpr (i.mpr (by omega))
    obtain ⟨z,k⟩ := endTest.mpr ne
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨y,f,k⟩⟩

theorem onArrivals (d : Option Bool) :
    (∃ z, Executes step (combine.append detect) (arrival d) z) ↔
    (fromO (wave d)).1.2 + (fromN (wave d)).1.1 ≠ 0 := by
  rw [(fixedLeft d).1,(fixedLeft d).2.1]
  exact (runsOn (arrival d) (-64) (near d) (atMiddle d)).2

end Seeker.Joint205
