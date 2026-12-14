/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_TheTrialForMatchedFlightsAndRemoteReception
title: Trial in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Trial153.lean and its original source and build records.
statement: The choice of which candidate word to offer is an argument. Both words use the same list of receiving operations and neither copies the source marks.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_matched_flights_and_remote_reception
import Theorems.Thm_APFSeeker_the_source_statements_for_matched_flights_and_remote_reception

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (preword before)

open Seeker.Route153 (flight arrival)

open Seeker.Receiver153 (listen)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Pair083 (named83)

namespace Seeker.Trial153

/-- The choice of which candidate word to offer is an argument. Both words use
the same list of receiving operations and neither copies the source marks. -/
def toReceiver (n : Fin 4) (actual offered : Bool) : LocalWord :=
  (preword n actual).append ((Source153.offer offered).append (flight offered))

end Seeker.Trial153
