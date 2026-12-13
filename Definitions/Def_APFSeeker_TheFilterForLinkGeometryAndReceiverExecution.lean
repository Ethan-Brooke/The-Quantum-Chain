/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheFilterForLinkGeometryAndReceiverExecution
title: Filter in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Filter142.lean and its original source and build records.
statement: Defines filter data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Filter142

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice seed next axis)

def cut (p : V3) : Joint2 := if p = site then gainFirst true (seed site) else zeroJ

def value (L : LinksQ) : Nat → V3 → Joint2
  | 0 => cut
  | n+1 => next L (axis n) (value L n)

def state (n : Nat) (L : LinksQ) : JField := slice (value L n)

def probe : V3 := ⟨0,-1,-3⟩

end Seeker.Filter142
