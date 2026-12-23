/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire
title: All four choices realize stable paid answers on the eight raw joints after one original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: All four choices realize stable paid answers on the eight raw joints after one original service. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_eight_positions_are_exactly_the_original_raw_joints_and_both_turns_act_as_indexed
import Theorems.Thm_APFSeeker_any_stable_family_of_paid_futures_has_the_product_exactly_when_it_loses_one_distinction_and_keeps_two
import Theorems.Thm_APFSeeker_the_same_three_preparations_measure_both_independent_contrasts_for_each_last_wire

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem respectsNumber (d : Bool) (A B : JointM) (e : number d A = number d B) :
    number d (knockFirst A) = number d (knockFirst B) ∧
    number d (knockSecond A) = number d (knockSecond B) := by
  have u := congrArg (fun z : GaussianInt => z.re) e
  have v := congrArg (fun z : GaussianInt => z.im) e
  cases d <;> constructor <;> ext <;>
    simp [number,productReading,conjReading,knockFirst,knockSecond] at u v ⊢ <;> omega

theorem onOriginal (p : paid C hr x w s) :
    ∃ u : Index → Local, (∀ g, atJoint C hr x s (point g) (u g)) ∧
    ∀ k : Keep, (∀ g, closesAt C hr x (history k (u g))) ∧
      stableAnswers (answersOf C x (fun g => history k (u g))) ∧
      ∀ g h, future C x (history k (u g)) (history k (u h)) ↔
        ∀ d, k d = true → number d (point g) = number d (point h) := by
  choose u up ready using actual p
  refine ⟨u,up,?_⟩
  intro k
  have law (g h : Index) := compareAt (up g) (up h) k
  refine ⟨fun g => ready g k,?_,law⟩
  let word := fun g => history k (u g)
  intro g h eq
  have jointEq := (law g h).mp ((answerEq C x word g h).mp eq)
  constructor
  · apply (answerEq C x word _ _).mpr
    apply (law _ _).mpr
    intro d kd
    rw [(rotation g).1,(rotation h).1]
    exact (respectsNumber d _ _ (jointEq d kd)).1
  · apply (answerEq C x word _ _).mpr
    apply (law _ _).mpr
    intro d kd
    rw [(rotation g).2.1,(rotation h).2.1]
    exact (respectsNumber d _ _ (jointEq d kd)).2

end Seeker.Close318
