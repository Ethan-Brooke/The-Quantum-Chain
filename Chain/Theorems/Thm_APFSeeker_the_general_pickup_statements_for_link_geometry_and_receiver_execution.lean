/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_general_pickup_statements_for_link_geometry_and_receiver_execution
title: General pickup in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, GeneralPickup142.lean and its original source and build records.
statement: Establishes general pickup results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheGeneralPickupForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.GeneralPickup142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open APFOne.TicksBeforePair (site)

open Seeker.Native142

open Seeker.Pickup142 (point startRow zeroN)

private theorem first (a b : ZMod 4) : combine a b (seed site) zeroJ = (iPow a startRow,zeroN) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem lower (L : LinksQ) : (value L 6 point).2 = iPow (ray L) startRow := by
  have s1 : value L 1 ⟨0,1,0⟩ = (iPow (L 1 site) startRow,zeroN) := by
    change combine (L 1 site) (-L 1 ⟨0,1,0⟩) (value L 0 site) (value L 0 ⟨0,2,0⟩) = _
    rw [Pickup142.dead L 0 ⟨0,2,0⟩ (by decide +kernel)]
    exact first _ _
  have s2 : value L 2 ⟨0,1,1⟩ = (iPow (L 2 ⟨0,1,0⟩ + L 1 site) startRow,zeroN) := by
    change combine (L 2 ⟨0,1,0⟩) (-L 2 ⟨0,1,1⟩) (value L 1 ⟨0,1,0⟩) (value L 1 ⟨0,1,2⟩) = _
    rw [s1,Pickup142.dead _ _ _ (by decide +kernel),Pickup142.throughUpper,← iPow_add]
  have s3 : value L 3 ⟨1,1,1⟩ = (iPow (L 0 ⟨0,1,1⟩ + (L 2 ⟨0,1,0⟩ + L 1 site)) startRow,zeroN) := by
    change combine (L 0 ⟨0,1,1⟩) (-L 0 ⟨1,1,1⟩) (value L 2 ⟨0,1,1⟩) (value L 2 ⟨2,1,1⟩) = _
    rw [s2,Pickup142.dead _ _ _ (by decide +kernel),Pickup142.throughUpper,← iPow_add]
  have s4 : value L 4 ⟨1,2,1⟩ = (iPow (L 1 ⟨1,1,1⟩ + (L 0 ⟨0,1,1⟩ + (L 2 ⟨0,1,0⟩ + L 1 site))) startRow,zeroN) := by
    change combine (L 1 ⟨1,1,1⟩) (-L 1 ⟨1,2,1⟩) (value L 3 ⟨1,1,1⟩) (value L 3 ⟨1,3,1⟩) = _
    rw [s3,Pickup142.dead _ _ _ (by decide +kernel),Pickup142.throughUpper,← iPow_add]
  have s5 : value L 5 ⟨1,2,2⟩ = (iPow (L 2 ⟨1,2,1⟩ + (L 1 ⟨1,1,1⟩ + (L 0 ⟨0,1,1⟩ + (L 2 ⟨0,1,0⟩ + L 1 site)))) startRow,zeroN) := by
    change combine (L 2 ⟨1,2,1⟩) (-L 2 ⟨1,2,2⟩) (value L 4 ⟨1,2,1⟩) (value L 4 ⟨1,2,3⟩) = _
    rw [s4,Pickup142.dead _ _ _ (by decide +kernel),Pickup142.throughUpper,← iPow_add]
  change (combine (L 0 ⟨-1,2,2⟩) (-L 0 point) (value L 5 ⟨-1,2,2⟩) (value L 5 ⟨1,2,2⟩)).2 = _
  rw [s5,Pickup142.intoLower,← iPow_add]
  rfl

theorem openPickup (L : LinksQ) : openFirstAt point false (state 6 L) := by
  rw [openIff]
  change (value L 6 point).2 ≠ zeroN
  rw [lower]
  generalize ray L = j
  fin_cases j <;> decide +kernel

end Seeker.GeneralPickup142
