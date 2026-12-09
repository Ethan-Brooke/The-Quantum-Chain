/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TwoWaysAtTwoPlacesUnderTheTubeFormTheJointsWeightsThereAndTheActionsThere
title: Two ways at two places. The weight the joint leaves with the first way at one place and the second at another, read at the corner both closing makings keep after the first way's word of one context at its place and the second way's word of another at its place; and the one world's actions there, each way's words read by that way's making at its own place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 17:24 Pacific: "Proceed". Amendments B and C to THE ONE PLAN (R4: two ways at two
 places, which call 34 does not cover and K4's composition needs). Pass 251's definitions of the joint under the
 tube form (wordsAt, ctxSideAt, ctxMatAt, runFirst, runSecond, sixMat, partMat, atAPlaceTube), and Sib's matrices
 of the joint at a place (makingM, firstM, secondM, quarterM).
status: SUPPLIED definition. Nothing is derived from the inputs. The tie's making keeps both ways at one place, so
 it is not among the actions at two places.
statement: in words.
 1. jointWeightAt2 L p q c d J: J held with the first way at p and the second at q alone; the first way's word of
    context c at p, then the second way's word of context d at q; the size squared of what is left at (p, q) on
    the corner the two closing makings keep.
 2. atTwoPlaces p q: each way's makings; the common quarter turn; the first way's six ticks and its word with a
    making partway at p, each read by the first way's making on either side; and the second way's at q, each read
    by the second way's making on either side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TwoPlaces
/-- 1. The joint's weight with the first way at p and the second at q. -/
def jointWeightAt2 (L : APFOne.Quarter.LinksQ) (p q : V3) (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) : ℝ :=
  Complex.normSq (toC (runSecond L (wordsAt q d) (runFirst L (wordsAt p c) (APFPaper6.TwoWaysGrid.onlyAtJ p q J)) p q)
    (ix (ctxSideAt p c), ix (ctxSideAt q d)))

/-- 2. The one world's actions with the first way at p and the second at q. -/
def atTwoPlaces (p q : V3) : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ M = quarterM ∨
    (∃ s, M = makingM true s * firstM (sixMat p)) ∨ (∃ s, M = makingM false s * secondM (sixMat q)) ∨
    (∃ s, M = makingM true s * firstM (partMat p)) ∨ (∃ s, M = makingM false s * secondM (partMat q))}

end APFOne.TwoPlaces
