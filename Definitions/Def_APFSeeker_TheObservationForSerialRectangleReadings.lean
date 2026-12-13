/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheObservationForSerialRectangleReadings
title: Observation in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Observation160.lean and its original source and build records.
statement: Defines observation data for serial rectangle readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_signed_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Observation160

open APFPaper1.Continuation APFOne APFOne.Quarter APFOne.TubesInSpace

open Seeker.Word160

open Seeker.Patterns139 (links)

open Seeker.Incidence139 (squareFlux)

open Seeker.TrialField140 (liftRoom)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

noncomputable abbrev launch (A : ℤ → ℤ → ZMod 4) (b : Bool) := liftRoom (links A) (start site b named83)

noncomputable abbrev finalRoom (A : ℤ → ℤ → ZMod 4) (k : Fin 2) :=
  Ledger160.finish .across (liftRoom (links A) (Trial142.served k))

end Seeker.Observation160
