/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_TheReceiverForMatchedFlightsAndRemoteReception
title: Receiver in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Receiver153.lean and its original source and build records.
statement: Exactly the same remote writer/keeper and the same two addressed rereads.
-/
import Theorems.Thm_APFSeeker_the_route_statements_for_matched_flights_and_remote_reception

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Trial150 (LocalWord launch)

open Seeker.TwoHomes145 (remote extra again)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Route153 (arrival)

namespace Seeker.Receiver153

/-- Exactly the same remote writer/keeper and the same two addressed rereads. -/
def listen : LocalWord := (writeServe remote).append again

end Seeker.Receiver153
