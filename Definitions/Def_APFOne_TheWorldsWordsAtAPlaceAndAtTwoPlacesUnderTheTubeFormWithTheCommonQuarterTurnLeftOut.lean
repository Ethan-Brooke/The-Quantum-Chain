/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheWorldsWordsAtAPlaceAndAtTwoPlacesUnderTheTubeFormWithTheCommonQuarterTurnLeftOut
title: The one world's actions under the tube form with the common quarter turn left out: at a place, the makings, the tie's makings, and each way's six ticks and word with a making partway, each read by that way's making; and with the first way at one place and the second at another, the same without the tie
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 18:27 Pacific: "Proceed", after this seat's report naming this as its next pick.
 Pass 251's atAPlaceTube and pass 254's atTwoPlaces, each with the common quarter turn left out; pass 247's
 atAPlaceWithTheLinkNoQuarter, the same at the single link. Sib's clause 21 note (pass 251's open item).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. atAPlaceTubeWords p: each way's makings; the tie's makings; the first way's six ticks and word with a making
    partway at p, each read by the first way's making on either side; and the second way's, read by its making.
 2. atTwoPlacesWords p q: each way's makings; the first way's six ticks and word with a making partway at p, read
    by its making; and the second way's at q, read by its making.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TwoWaysAtTwoPlacesUnderTheTubeFormTheJointsWeightsThereAndTheActionsThere

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TubeWords
/-- 1. The actions at a place with the common quarter turn left out. -/
def atAPlaceTubeWords (p : V3) : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨
    (∃ s, M = makingM true s * firstM (sixMat p)) ∨ (∃ s, M = makingM false s * secondM (sixMat p)) ∨
    (∃ s, M = makingM true s * firstM (partMat p)) ∨ (∃ s, M = makingM false s * secondM (partMat p))}

/-- 2. The actions at two places with the common quarter turn left out. -/
def atTwoPlacesWords (p q : V3) : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨
    (∃ s, M = makingM true s * firstM (sixMat p)) ∨ (∃ s, M = makingM false s * secondM (sixMat q)) ∨
    (∃ s, M = makingM true s * firstM (partMat p)) ∨ (∃ s, M = makingM false s * secondM (partMat q))}

end APFOne.TubeWords
