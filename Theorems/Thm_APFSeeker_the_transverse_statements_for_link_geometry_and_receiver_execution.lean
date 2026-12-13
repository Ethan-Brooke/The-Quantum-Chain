/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_transverse_statements_for_link_geometry_and_receiver_execution
title: Transverse in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Transverse142.lean and its original source and build records.
statement: Establishes transverse results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheTransverseForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Transverse142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays APFSib.Links

open Seeker.Native142 Seeker.Incidence139

open APFOne.TicksBeforePair (site)

theorem horizontal (p : Place) : squareFlux altered 2 p = squareFlux (Geometry142.link false) 2 p := by
  simp [squareFlux,APFOne.SibsFluxClosure.loopCount,altered]

theorem closed (L : LinksQ) : APFOne.TubesInSpace.closure (squareFlux L) := by
  intro p
  simp [squareFlux,APFOne.SibsFluxClosure.loopCount,APFOne.TubesInSpace.up,APFPaper6.MarkGrid.ahead]
  abel

theorem plane : LocalLoop141.turned altered = LocalLoop141.turned (Geometry142.link false) := by
  ext p
  simp [LocalLoop141.turned,horizontal]

theorem atCut : value altered 6 Pickup142.point = value (Geometry142.link false) 6 Pickup142.point := by
  decide +kernel

theorem nativeCut : madeFirstF Pickup142.point false (state 6 altered) = slice prepared := by
  have hr : (value altered 6 Pickup142.point).2 = Pickup142.startRow := by decide +kernel
  funext p q
  by_cases hp : p = Pickup142.point <;> by_cases hq : q = site <;>
    simp [madeFirstF,state,slice,prepared,hp,hq,gainFirst,hr,zeroJ]

theorem terminal : lastRow detector = zeroJ := by decide +kernel

theorem dark : ¬ openFirstAt detector true (five altered (madeFirstF Pickup142.point false (state 6 altered))) := by
  rw [nativeCut]
  simp only [five,sliceTick]
  rintro ⟨q,h⟩
  change (slice lastRow detector q).1 ≠ _ at h
  by_cases hq : q = site <;> simp [slice,hq,terminal,zeroJ] at h

end Seeker.Transverse142
