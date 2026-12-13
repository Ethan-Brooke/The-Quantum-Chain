/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheMirrorFactorForRegisteredLocalActions
title: Mirror factor in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, MirrorFactor146.lean and its original source and build records.
statement: Defines mirror factor data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_mirrored_split_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.TicksBeforePair (site)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Exchange146

def reflectedPacket (p : V3) : Num4 := if p = site then ⟨-32,0,0,0⟩ else ⟨0,0,0,0⟩

end Seeker.Exchange146
