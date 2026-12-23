/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_two_knocks_move_indistinguishable_answers_together_on_all_eight_sign_joints
title: Answers stable under the two single knocks are stable under any displacement of the eight raw joints
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Answers stable under the two single knocks are stable under any displacement of the eight raw joints. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheEightReachedRawJointsIndexedByQuarterTurnsAndASimultaneousTurn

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

variable {V : Type*} {r : Index → V}

theorem shift (st : stableAnswers r) {x y : Index} (h : r x = r y) (z : Index) :
    r (x+z) = r (y+z) := by
  let good (g : Index) := r (x + g) = r (y + g)
  have advance (g : Index) (a : good g) : good (g + firstStep) := by
    unfold good
    rw [← add_assoc,← add_assoc]
    exact (st _ _ a).1
  have across (g : Index) (a : good g) : good (g + secondStep) := by
    unfold good
    rw [← add_assoc,← add_assoc]
    exact (st _ _ a).2
  have z0 : good 0 := by simpa only [good,add_zero] using h
  have z1 := advance _ z0
  have z2 := advance _ z1
  have z3 := advance _ z2
  have s0 := across _ z1
  have s1 := across _ z2
  have s2 := across _ z3
  have s3 := across _ z0
  change good z
  rcases z with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact z0
  · exact s0
  · exact z1
  · exact s1
  · exact z2
  · exact s2
  · exact z3
  · exact s3

theorem displace (st : stableAnswers r) (g h : Index) :
    r g = r h ↔ r 0 = r (h-g) := by
  constructor
  · intro e
    simpa only [sub_eq_add_neg, add_neg_cancel] using shift st e (-g)
  · intro e
    simpa only [zero_add,sub_add_cancel] using shift st e g

end Seeker.Close318
