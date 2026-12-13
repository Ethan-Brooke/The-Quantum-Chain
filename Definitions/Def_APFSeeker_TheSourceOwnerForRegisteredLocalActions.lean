/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSourceOwnerForRegisteredLocalActions
title: Source owner in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceOwner146.lean and its original source and build records.
statement: Defines source owner data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_source_named_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open Seeker.Return (cls)

open APFPaper6.TwoWaysGrid (onlyAtJ openAt madeF pairF)

namespace Seeker.SourceCut146

def point (p : V3) (j : Num4) (q : V3) : Num4 := if q = p then j else ⟨0,0,0,0⟩

def up : Num4 := ⟨1,0,0,0⟩

def down : Num4 := ⟨0,0,1,0⟩

def negDown : Num4 := ⟨0,0,-1,0⟩

end Seeker.SourceCut146
