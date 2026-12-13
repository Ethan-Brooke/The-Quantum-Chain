/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_TheOfferForNativeRelayOnAFixedFlight
title: Offer in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Offer157.lean and its original source and build records.
statement: Only the offered mark port and the preflight switch are parameters. The flight and the remote receiver below are literal, fixed words.
-/
import Theorems.Thm_APFSeeker_the_gate_statements_for_native_relay_on_a_fixed_flight
import Theorems.Thm_APFSeeker_the_relay_statements_for_native_relay_on_a_fixed_flight
import Theorems.Thm_APFSeeker_the_dark_prep_statements_for_native_relay_on_a_fixed_flight

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper6 APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.TwoHomes145 (remote)

open Seeker.Signal152 (delivered)

open Seeker.NativeFlight134 (flight endRoom)

open Seeker.Gate157 (setup prepRoom)

namespace Seeker.Offer157

/-- Only the offered mark port and the preflight switch are parameters. The flight
and the remote receiver below are literal, fixed words. -/
def toReceiver (n : Fin 4) (sender offer extra : Bool) : LocalWord :=
  (setup n sender offer extra).append flight

noncomputable def arrival (n : Fin 4) (sender extra : Bool) : Room :=
  endRoom (prepRoom extra (delivered n sender))

end Seeker.Offer157
