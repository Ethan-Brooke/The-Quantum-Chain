/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_any_stable_family_of_paid_futures_has_the_product_exactly_when_it_loses_one_distinction_and_keeps_two
title: An exact criterion on arbitrary paid futures for the eight positions with no additive hypothesis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: An exact criterion on arbitrary paid futures for the eight positions with no additive hypothesis. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Definitions.Def_APFSeeker_AllPaidContinuationAnswersFromAnIndexedFamilyOfOriginalHistories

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

theorem answerEq (C : NNReal) (x : Room) (u : Index → Local) (g h : Index) :
    answersOf C x u g = answersOf C x u h ↔ future C x (u g) (u h) := by
  constructor
  · intro e j f
    exact Iff.of_eq (congrFun e ⟨j,f⟩)
  · intro a
    funext f
    exact propext (a f.2)

theorem futureCriterion (C : NNReal) (x : Room) (u : Index → Local)
    (st : stableAnswers (answersOf C x u)) :
    (∀ g h, future C x (u g) (u h) ↔ productReading (point g) = productReading (point h)) ↔
      (∃ g h, g ≠ h ∧ future C x (u g) (u h)) ∧
      ¬ future C x (u 0) (u togetherStep) ∧ ¬ future C x (u 0) (u halfStep) := by
  have loss : ¬ Function.Injective (answersOf C x u) ↔
      ∃ g h, g ≠ h ∧ future C x (u g) (u h) := by
    constructor
    · intro e
      by_contra no
      exact e (fun {g h} eq => by
        by_contra ne
        exact no ⟨g,h,ne,(answerEq _ _ _ _ _).mp eq⟩)
    · rintro ⟨g,h,n,f⟩ inj
      exact n (inj ((answerEq _ _ _ _ _).mpr f))
  simpa only [loss,Ne,answerEq] using signIff st

end Seeker.Close318
