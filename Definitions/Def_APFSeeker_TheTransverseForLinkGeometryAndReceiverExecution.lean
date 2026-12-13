/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheTransverseForLinkGeometryAndReceiverExecution
title: Transverse in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Transverse142.lean and its original source and build records.
statement: A single vertical quarter-turn added away from the original service and pickup.
-/
import Theorems.Thm_APFSeeker_the_pickup_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Transverse142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays APFSib.Links

open Seeker.Native142 Seeker.Incidence139

open APFOne.TicksBeforePair (site)

/-- A single vertical quarter-turn added away from the original service and pickup. -/
def altered : LinksQ := fun k p => if k = 2 ∧ p = ⟨0,3,2⟩ then 1 else Geometry142.link false k p

def prepared (p : V3) : Joint2 := if p = Pickup142.point then (⟨0,0,0,0⟩,Pickup142.startRow) else zeroJ

def five (L : LinksQ) (f : JField) : JField :=
  let tick := fun k => tickFirstThrough k (L k)
  tick 2 (tick 1 (tick 0 (tick 2 (tick 1 f))))

def lastRow : V3 → Joint2 :=
  next altered 2 (next altered 1 (next altered 0 (next altered 2 (next altered 1 prepared))))

def detector : V3 := ⟨1,2,4⟩

end Seeker.Transverse142
