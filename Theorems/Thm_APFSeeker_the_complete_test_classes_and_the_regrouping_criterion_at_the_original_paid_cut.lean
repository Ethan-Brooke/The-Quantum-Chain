/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_complete_test_classes_and_the_regrouping_criterion_at_the_original_paid_cut
title: The three classes of paid questions and an exact physical criterion for preserving ties under regrouping
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The three classes of paid questions and an exact physical criterion for preserving ties under regrouping.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_only_common_answers_for_the_relative_reading_factor_through_one_parity
import Theorems.Thm_APFSeeker_the_ordinary_reading_keeps_the_sum_and_two_adjacent_relative_readings_keep_the_alternating_sum
import Theorems.Thm_APFSeeker_one_common_continuation_per_remaining_sign_is_exactly_constancy_on_the_first_record

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem paidSum {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (T : Question) :
    allThree hr x s w false T ↔ ∃ f : Signs → Bool, ∀ a b c, T a b c = f (total a b c) :=
  (triangleIff p false T).trans (sumOnly T)

theorem paidParity {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (T : Question) :
    allThree hr x s w true T ↔ ∃ f : Bool → Bool, ∀ a b c, T a b c = f (evenTest a b c) :=
  (triangleIff p true T).trans (parityOnly T)

theorem paidAdjacent {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (T : Question) :
    (available hr x s w true T ∧ available hr x s w true (bc T)) ↔
      ∃ f : Signs → Bool, ∀ a b c, T a b c = f (alternating a b c) := by
  rw [binding p,binding p]
  exact adjacentOnly T

theorem sumSees : sensitive (fun a b c => face (total a b c)) :=
  ⟨origin,origin,origin,by decide⟩

theorem twoSee : sensitive (fun a b c => face (alternating a b c)) :=
  ⟨origin,origin,origin,by decide⟩

theorem paidCriterion {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (m : Bool) :
    regroup (result m) unpack ↔ ∃ T, allThree hr x s w m T ∧ sensitive T := by
  constructor
  · intro g
    have e := (Join235.which m).mp g
    subst m
    exact ⟨_,(paidSum p _).mpr ⟨face,fun _ _ _ => rfl⟩,sumSees⟩
  · rintro ⟨T,k,z⟩
    have t := (triangleIff p m T).mp k
    have d := forcesChange t z
    cases m
    · exact positiveTies
    · obtain ⟨a,b,n⟩ := d
      exact (n (differenceStays a b)).elim

theorem leftRightNotEnough {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) :
    let T : Question := fun a b c => face (alternating a b c)
    available hr x s w true T ∧ available hr x s w true (bc T) ∧
      sensitive T ∧ ¬ available hr x s w true (ac T) := by
  intro T
  obtain ⟨u,v⟩ := (paidAdjacent p T).mpr ⟨face,fun _ _ _ => rfl⟩
  exact ⟨u,v,twoSee,fun f => noCommonDecoder unpack
    ((paidCriterion p true).mpr ⟨T,⟨u,f,v⟩,twoSee⟩)⟩

end Seeker.Factor236
