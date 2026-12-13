/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSplitPlacesForRegisteredLocalActions
title: Split places in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitPlaces146.lean and its original source and build records.
statement: Defines split places data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_split_trial_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (afterLap)

open Seeker.TwoHomes145 (remote closed)

namespace Seeker.Split146

def atPlace (axis : Bool) (p : V3) (s : Bool) : Word Fr gTwo gTwo :=
  .single (.grid _ (.mk (0,0) axis p s))

end Seeker.Split146
