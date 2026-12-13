/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheSourceHistoryForFieldReadingsOnTheTwoLinkSources
title: Source history in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, SourceHistory144.lean and its original source and build records.
statement: Sum of the two oriented xy-loop counts used by the original receiver, modulo four.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.SourceHistory144

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6.TurnRule3

open Seeker.Sides143 (table)

/-- Sum of the two oriented xy-loop counts used by the original receiver, modulo four. -/
def total (L : LinksQ) : ZMod 4 :=
  SibsFluxClosure.loopCount L 0 1 ⟨0,2,0⟩ + SibsFluxClosure.loopCount L 0 1 ⟨0,4,0⟩

end Seeker.SourceHistory144
