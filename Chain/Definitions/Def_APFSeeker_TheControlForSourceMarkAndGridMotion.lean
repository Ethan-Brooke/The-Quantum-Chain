/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 156
name: APFSeeker_TheControlForSourceMarkAndGridMotion
title: Control in the source mark and grid motion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 156, Control156.lean and its original source and build records.
statement: The sender intervention is part of the preparation. The continuation uses one fixed flight and then the original detector for either sender setting.
-/
import Theorems.Thm_APFSeeker_the_current_statements_for_centre_charge_and_field_readings
import Theorems.Thm_APFSeeker_the_trial_statements_for_matched_flights_and_remote_reception

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TurnWriter (writeServe)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (preword before)

open Seeker.Route153 (flight arrival)

open Seeker.Receiver153 (listen)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.TwoHomes145 (remote)

open Seeker.Current155 (integrated wordTicks)

namespace Seeker.Control156

/-- The sender intervention is part of the preparation. The continuation uses
one fixed flight and then the original detector for either sender setting. -/
def travel (n : Fin 4) (sender route : Bool) : LocalWord :=
  (preword n sender).append (flight route)

end Seeker.Control156
