/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_same_two_steps_in_each_way_send_the_difference_back_to_the_hub
title: At the aligned clock the hub receives the difference while the off diagonal entries retain the sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: At the aligned clock the hub receives the difference while the off diagonal entries retain the sum. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AMidpointPairMakingAndTheReturnToTheHub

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

theorem returnedSquare (b : Option Bool) :
    let v := near b
    let q : V3 := ⟨1,1,-1⟩
    returned v hub hub = answerAt v ∧
    returned v hub q = (⟨0,-(v+64),0,0⟩,Joint203.blank) ∧
    returned v q hub = (⟨0,v+64,0,0⟩,Joint203.blank) ∧
    returned v q q = answerAt v := by
  rcases b with _|(_|_) <;> decide +kernel

theorem carries (b : Option Bool) :
    returned (near b) hub hub =
      (⟨(fromO (wave b)).1.2 + (fromN (wave b)).1.1,0,0,0⟩,Joint203.blank) := by
  rw [(returnedSquare b).1,(fixedLeft b).1,(fixedLeft b).2.1]
  rcases b with _|(_|_) <;> decide

theorem returnGuard (b : Option Bool) :
    gainPair true (returned (near b) hub hub) ≠ zeroJ ↔
    (fromO (wave b)).1.2 + (fromN (wave b)).1.1 ≠ 0 := by
  rw [carries,(fixedLeft b).1,(fixedLeft b).2.1]
  rcases b with _|(_|_) <;> decide

theorem signalIff (b : Option Bool) :
    gainPair true (returned (near b) hub hub) ≠ zeroJ ↔ b = none := by
  rw [returnGuard,← fromInputs,testIff]

theorem otherCorner (b : Option Bool) :
    returned (near b) hub ⟨1,1,-1⟩ ≠ zeroJ := by
  rw [(returnedSquare b).2.1]
  rcases b with _|(_|_) <;> decide

end Seeker.Joint205
