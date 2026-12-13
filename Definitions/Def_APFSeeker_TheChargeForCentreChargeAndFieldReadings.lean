/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_TheChargeForCentreChargeAndFieldReadings
title: Charge in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Charge155.lean and its original source and build records.
statement: Signed imaginary singlet line containing the remote bright and dark cells.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_matched_flights_and_remote_reception
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open Seeker.TwoHomes145 (remote)

open Seeker.Signal152 (before)

open Seeker.Route153 (arrival)

namespace Seeker.Charge155

/-- Signed imaginary singlet line containing the remote bright and dark cells. -/
def opposed (a : ℤ) : TwoWays.Joint2 := (⟨0, 0, 0, -a⟩, ⟨0, a, 0, 0⟩)

noncomputable def port (n : Fin 4) (arm : Bool) : TwoWays.Joint2 :=
  (arrival arm (before n arm)).1.2 remote remote

end Seeker.Charge155
