/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_eight_positions_are_exactly_the_original_raw_joints_and_both_turns_act_as_indexed
title: All eight arrays are reachable and each index step acts by the specified raw knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: All eight arrays are reachable and each index step acts by the specified raw knock. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheEightReachedRawJointsIndexedByQuarterTurnsAndASimultaneousTurn
import Theorems.Thm_APFSeeker_the_choice_wire_preserves_the_original_service_and_every_paid_prefix_condition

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

theorem rotation (g : Index) :
    point (g + firstStep) = knockFirst (point g) ∧
    point (g + secondStep) = knockSecond (point g) ∧
    point (g + togetherStep) = knockFirst (knockSecond (point g)) ∧
    point (g + halfStep) = -point g := by
  rcases g with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

theorem allSigns (a b : Signs) : ∃ g : Index, pairM (valNum a) (valNum b) = point g := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨m,n⟩
  cases i <;> cases j <;> cases m <;> cases n <;> decide

theorem actual (p : paid C hr x w s) (g : Index) :
    ∃ u, atJoint C hr x s (point g) u ∧ ∀ k, closesAt C hr x (history k u) := by
  have cover : ∃ a b : Signs, pairM (valNum a) (valNum b) = point g := by
    rcases g with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a,b,e⟩ := cover
  obtain ⟨u,z,h,f,i,j,_⟩ := sixteen p a b
  refine ⟨u,⟨z,h,f,?_⟩,fun k => ⟨_,post k h⟩⟩
  rw [Meet317.raw,i,j,e]

end Seeker.Close318
