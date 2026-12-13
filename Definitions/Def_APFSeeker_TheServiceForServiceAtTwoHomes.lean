/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheServiceForServiceAtTwoHomes
title: Service in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Service145.lean and its original source and build records.
statement: Defines service data for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_arrival_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Return (cls)

namespace Seeker.TwoHomes145

def written (m : Seeker.Contact.Memory) := act (writer remote) (arrived (flatFinish m))

def closed (m : Seeker.Contact.Memory) := ServingMotion.finish (written m)

def history := (Coupling.trial.append fly).append (writeServe remote)

def extra : Rec gTwo := Sum.inl (pairKey remote)

end Seeker.TwoHomes145
