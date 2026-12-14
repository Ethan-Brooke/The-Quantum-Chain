/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheBindingForRegisteredLocalActions
title: Binding in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Binding146.lean and its original source and build records.
statement: Defines binding data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_move_test_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_source_owner_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper6.TwoWaysGrid (pairF)

open Seeker.Dispatch (Room)

open Seeker.Split146 (whereAt endpoint)

open Seeker.SourceCut146 (acquire response point up down negDown)

open Seeker.Address146 (move)

namespace Seeker.Binding146

def control (p : V3) (a : Bool) := (acquire a p true).append (move p a)

def amplify : Num4 → Num4
  | ⟨r,i,s,t⟩ => ⟨32*r,32*i,32*s,32*t⟩

end Seeker.Binding146
