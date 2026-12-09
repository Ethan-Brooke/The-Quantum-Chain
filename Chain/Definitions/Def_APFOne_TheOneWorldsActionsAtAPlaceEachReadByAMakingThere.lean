/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheOneWorldsActionsAtAPlaceEachReadByAMakingThere
title: The one world's actions at a place, each word read by a making there as call 35 rules: each way's makings, the tie's makings, the common quarter turn, and each way's word with a making partway followed by that way's making at the place on either side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 10:12 and 10:13 Pacific, call 35 (Sib's ruling record of 10:15). Sib's point of
 reading of 10:39 (her matched reading of pass 242, section 3). Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin.
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. atAPlaceReadByMakings: the matrices of each way's two makings, the tie's two makings, the common quarter
    turn, and, for each side, the first way's word with a making partway followed by the first way's making
    on that side, and the same for the second way.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin

set_option autoImplicit false
open APFPaper6.TurnRule3 Matrix Complex APFSib.Place

namespace APFOne.AtAPlace

/-- 1. The one world's actions at a place, each word read by a making there. -/
def atAPlaceReadByMakings : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨ M = quarterM ∨ (∃ s, M = makingM true s * firstM Amat) ∨
    (∃ s, M = makingM false s * secondM Amat)}

end APFOne.AtAPlace
