/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSplitTrialForRegisteredLocalActions
title: Split trial in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitTrial146.lean and its original source and build records.
statement: Defines split trial data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_split_field_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote closed extra checked)

open Seeker.Return (cls)

namespace Seeker.Split146

def get (axis : Bool) : Word Fr gTwo gTwo := .cons (make axis) (.single (check axis))

def flight := (lap true).append (lap true)

def history (first : Bool) := ((checked.append flight).append (get first)).append (get (!first))

noncomputable def spent := insert (packetKey true) (insert (packetKey false) (insert extra keys))

end Seeker.Split146
