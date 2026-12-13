/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheDeviceForFieldContributionsAndSourceChanges
title: Device in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Device158.lean and its original source and build records.
statement: A fixed ordinary word which admits only the unturned offer at its first test, and performs the unchanged flight on that successful input.
-/
import Theorems.Thm_APFSeeker_the_result_statements_for_native_relay_on_a_fixed_flight

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (loaded delivered)

open Seeker.Offer157 (arrival toReceiver)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Device158

/-- A fixed ordinary word which admits only the unturned offer at its first
test, and performs the unchanged flight on that successful input. -/
def bypass : LocalWord :=
  ((Signal152.target (Gate157.port false)).append (Gate157.prepWord false)).append NativeFlight134.flight

end Seeker.Device158
