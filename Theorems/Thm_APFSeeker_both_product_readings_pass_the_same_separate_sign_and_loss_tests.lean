/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_both_product_readings_pass_the_same_separate_sign_and_loss_tests
title: The sum and difference of phases both lose each individual parity and respect the two positive local turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: The sum and difference of phases both lose each individual parity and respect the two positive local turns.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSignTestsAndTwoNativeRecorders

set_option autoImplicit false

namespace Seeker.Hand234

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

theorem turnLeft (diff : Bool) (a b : Signs) :
    result diff (spin a) b = ⟨-(result diff a b).im,(result diff a b).re⟩ := by
  rcases a with ⟨p,q⟩
  rcases b with ⟨r,s⟩
  cases diff <;> cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem turnRight (diff : Bool) (a b : Signs) :
    result diff a (spin b) = if diff then ⟨(result diff a b).im,-(result diff a b).re⟩
      else ⟨-(result diff a b).im,(result diff a b).re⟩ := by
  rcases a with ⟨p,q⟩
  rcases b with ⟨r,s⟩
  cases diff <;> cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem twoStable (diff : Bool) : stable (result diff) := by
  intro a b c d e
  rw [turnLeft,turnLeft,turnRight,turnRight,e]
  exact ⟨rfl,rfl⟩

theorem twoLost (diff : Bool) : lost (result diff) := by
  let a : Signs := (false,false)
  let b : Signs := if diff then spin a else spin (spin (spin a))
  have same : result diff a a = result diff (spin a) b := by cases diff <;> decide
  exact ⟨⟨a,a,spin a,b,same,by decide⟩,⟨a,a,spin a,b,same,by cases diff <;> decide⟩⟩

theorem bothSeeHalf (diff : Bool) : seesHalf (result diff) := by
  refine ⟨(false,false),(false,false),?_⟩
  cases diff <;> decide

theorem sumMoves (a b : Signs) : result false (spin a) (spin b) ≠ result false a b := by
  rcases a with ⟨p,q⟩
  rcases b with ⟨r,s⟩
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem differenceStays (a b : Signs) : result true (spin a) (spin b) = result true a b := by
  rw [turnLeft,turnRight]
  simp

theorem productTurn : commonTurn times := by
  intro a b
  change result false (spin a) b = result false a (spin b)
  rw [turnLeft,turnRight]
  rfl

end Seeker.Hand234
