/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheOneWorldsActionsAtAPlaceWithTheLinkLeavingOutTheCommonQuarterTurn
title: With one link of count one, the one world's actions at a place, each word read by a making there, with the common quarter turn left out
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 13:31 Pacific: "yes, proceed as advised" (Amendment C to THE ONE PLAN, step 1).
 Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint (pass 246).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. atAPlaceWithTheLinkNoQuarter: the makings, the tie's makings, and each way's six ticks and word with a making
    partway, each followed by a making of that way; the set of pass 246 with the common quarter turn left out.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint

set_option autoImplicit false
open Matrix APFSib.Place

namespace APFOne.WithTheLink

/-- 1. The actions at a place with the link, the common quarter turn left out. -/
def atAPlaceWithTheLinkNoQuarter : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨
    (∃ s, M = makingM true s * firstM Fmat) ∨ (∃ s, M = makingM false s * secondM Fmat) ∨
    (∃ s, M = makingM true s * firstM Pmat) ∨ (∃ s, M = makingM false s * secondM Pmat)}

end APFOne.WithTheLink
