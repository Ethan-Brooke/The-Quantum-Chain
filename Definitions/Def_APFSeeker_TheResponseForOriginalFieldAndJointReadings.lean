/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheResponseForOriginalFieldAndJointReadings
title: Response in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Response141.lean and its original source and build records.
statement: Both output sides and both unit inputs in the native readRow, for the very same translated word.
-/
import Theorems.Thm_APFSeeker_the_tube_across_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.Response141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.SibsCarryingByComplexMultiples

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell

open Seeker.TubeAcross141 (zero adjacent)

open Matrix

open scoped Matrix

def probe : List WorldStep := [.tick 0,.tick 0,.tick 1,.tick 0,.tick 1,.tick 0]

def aheadTwo : V3 := ⟨2,0,0⟩

/-- Both output sides and both unit inputs in the native readRow, for the very
    same translated word. -/
noncomputable def response (a : V3) : Matrix (Fin 2) (Fin 2) ℂ := fun i =>
  readRow tubeLinks (moveWord a probe) (shiftV zero a) (shiftV aheadTwo a) (i == 0)

def field (a : V3) (v : Num4) := runW tubeLinks (moveWord a probe)
  (onlyAt (shiftV zero a) v) (shiftV aheadTwo a)

def site : Fin 4 → V3 := ![zero,adjacent 0,adjacent 1,adjacent 2]

noncomputable def pack (a b : Num4) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![partC true a,partC true b;partC false a,partC false b]

noncomputable def total (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (Mᴴ * M).trace

end Seeker.Response141
