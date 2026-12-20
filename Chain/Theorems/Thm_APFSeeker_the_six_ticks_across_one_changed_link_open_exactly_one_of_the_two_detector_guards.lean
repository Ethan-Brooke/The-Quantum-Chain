/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_six_ticks_across_one_changed_link_open_exactly_one_of_the_two_detector_guards
title: The original traveling field traverses the changed link and opens a fresh detector exactly on the changed table
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The original traveling field traverses the changed link and opens a fresh detector exactly on the changed table. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLinksAndOneCommonDetectorAfterOriginalService

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

open Seeker.Native142 (value)

theorem entering (a : Bool) :
    value (table a) 2 near = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  cases a <;> decide +kernel

theorem crossing (a : Bool) :
    value (table a) 3 ⟨1,1,1⟩ =
      if a then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  cases a <;> decide +kernel

theorem otherArm (a : Bool) :
    value (table a) 3 ⟨-1,1,1⟩ = value tubeFormLinks 3 ⟨-1,1,1⟩ ∧
    value (table a) 3 ⟨-1,1,1⟩ ≠ zeroJ := by
  cases a <;> decide +kernel

theorem meeting (a : Bool) :
    value (table a) 6 port =
      if a then (⟨0,0,0,0⟩,⟨-4,-4,4,-4⟩) else zeroJ := by
  cases a <;> decide +kernel

theorem guard (a : Bool) (k : Fin 2) : runsQO mk (arrive a k) ↔ a = true := by
  change TwoWaysGrid.openFirstAt port false
    (reached 6 (liftRoom (table a) (served k))).1.1.2 ↔ _
  rw [Trial142.physicalField,Native142.openIff,meeting]
  cases a <;> simp [TwoWays.firstOpen,zeroJ,Num4.mk.injEq]

end Seeker.Link226
