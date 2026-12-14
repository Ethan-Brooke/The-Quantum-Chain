/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheFieldFrameForFieldReadingsOnTheTwoLinkSources
title: Field frame in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, FieldFrame144.lean and its original source and build records.
statement: A specified spatial comparison path through x=0, with the negative steps charged their signed link counts. This is transport of coordinates.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.FieldFrame144

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links

open APFOne.TicksBeforePair (site)

open APFPaper6.MarkWorld (partOn)

def left : V3 := ⟨1,-2,1⟩

def right : V3 := ⟨1,0,-1⟩

/-- A specified spatial comparison path through x=0, with the negative
    steps charged their signed link counts. This is transport of coordinates. -/
def path (L : LinksQ) : ZMod 4 :=
  - L 0 ⟨0,-2,1⟩ + L 1 ⟨0,-2,1⟩ + L 1 ⟨0,-1,1⟩ -
    L 2 ⟨0,0,0⟩ - L 2 ⟨0,0,-1⟩ + L 0 ⟨0,0,-1⟩

def component (F : JField) (p : V3) : Num4 := partOn true (F p site).2

def aligned (L : LinksQ) (F : JField) : Prop :=
  iPow (path L) (component F left) = component F right

end Seeker.FieldFrame144
