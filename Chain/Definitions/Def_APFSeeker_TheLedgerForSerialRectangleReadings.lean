/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheLedgerForSerialRectangleReadings
title: Ledger in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Ledger160.lean and its original source and build records.
statement: Defines ledger data for serial rectangle readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_word_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Ledger160

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6

open Seeker.Trial142 (context tick reached)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Word160

def pickupAddr (r : Route) : Rec gTwo := Sum.inl (pickupKey r)

def detectorAddr (r : Route) : Rec gTwo := Sum.inl (detectorKey r)

noncomputable def six (r : Route) := insert (pickupAddr r) Receiver148.paid

noncomputable def seven (r : Route) := insert (detectorAddr r) (six r)

def sample (r : Route) (z : StQ gTwo) := atSecond r (arrived r (written z))

def finish (r : Route) (z : StQ gTwo) := terminal r (sample r z)

end Seeker.Ledger160
