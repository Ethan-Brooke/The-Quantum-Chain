/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_TheRereadForServiceAtTwoHomes
title: Reread in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Reread145.lean and its original source and build records.
statement: Defines reread data for service at two homes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_service_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

namespace Seeker.TwoHomes145

def readHome (p : V3) : Word Fr gTwo gTwo := .single (.grid _ (.rdPair (0,0) p false))

def again := (readHome remote).append (readHome site)

def checked := history.append again

end Seeker.TwoHomes145
