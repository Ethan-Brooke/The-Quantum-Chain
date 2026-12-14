/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_TheBypassForPerpendicularStripReading
title: Bypass in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Bypass148.lean and its original source and build records.
statement: Defines bypass data for perpendicular strip reading, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Bypass148

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Trial142 (context tick reached served)

open TrialField140 (liftRoom)

open Receiver148 (pick pickupKey detectorKey pickupAddr toCut cut)

def align : Word Fr (context 13) gTwo := .cons (tick 13) (.single (tick 14))

def advance (s : StQ (context 13)) : StQ gTwo := actQO (tick 14) (actQO (tick 13) s)

def whole (k : Fin 2) : Word Fr gTwo gTwo := (Knock132.wholeWord k).append (toCut.append align)

end Seeker.Bypass148
