/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheResultForModulatorIdentification
title: Result in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Result150.lean and its original source and build records.
statement: The actual named keeper supplies the restoration value for this offered word.
-/
import Theorems.Thm_APFSeeker_the_timed_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_scratch_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_trial_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (history home launch Complete)

open Seeker.Prepare150 (atPhase reached)

open Seeker.Timed150 (j)

namespace Seeker.Result150

/-- The actual named keeper supplies the restoration value for this offered word. -/
noncomputable def dark (k : Fin 2) := Tap150.calibrated (j k 7) false (.beside marked (Pair083.named83.1 0))

def bright (k : Fin 2) := Tap150.test (j k 7)

end Seeker.Result150
