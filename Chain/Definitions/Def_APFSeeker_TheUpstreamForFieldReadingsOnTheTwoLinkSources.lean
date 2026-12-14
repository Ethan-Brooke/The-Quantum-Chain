/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheUpstreamForFieldReadingsOnTheTwoLinkSources
title: Upstream in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Upstream144.lean and its original source and build records.
statement: The common four-tick stem is an actual prefix of each later offer.
-/
import Theorems.Thm_APFSeeker_the_sides_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Upstream144

open APFPaper1.Continuation APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField)

open APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Trial143 (launch serviceEnd)

open Trial142 (clock context tick reached flight)

open Sides143 (table)

def left : V3 := ⟨1,-2,1⟩

def right : V3 := ⟨1,0,-1⟩

def amplitude (F : JField) (p : V3) := (F p site).2.r

def same (F : JField) := amplitude F left = amplitude F right

noncomputable def point4 (L : LinksQ) (k : Fin 2) := reached 4 (serviceEnd L k)

/-- The common four-tick stem is an actual prefix of each later offer. -/
def stem (k : Fin 2) : Word Fr gTwo (context 4) := (Knock132.wholeWord k).append (flight 4)

def sixth : Fr (context 5) gTwo := tick 5

def rest (side : Bool) : Word Fr (context 4) gTwo :=
  (Word.single (tick 4)).append ((Word.single sixth).append
    ((Word.single PlanarTrial142.pick).append ((flight 11).append (Word143.close side))))

end Seeker.Upstream144
