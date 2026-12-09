/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTiesLoopUnderTheTubeFormTheFirstWaysWordWithTwoMakingsTheRepeatClosedByThePairMakingOnOppositeSidesAndSixHeld
title: The tie's loop under the tube form. A word of the first way, from the origin: nine ticks, a making at (1, 1, 1) on the side against, three ticks, a making at (0, 0, 2) on the side against, and six ticks; one repeat of the joint word, held with both ways at the origin, closed by the tie's making there on opposite sides after six ticks of the second way; a joint with six held on the corner (against, with); and the matrix by which the first way's word acts at the origin
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 16:31 Pacific: "Coordiaation read and note to sib then back to work". This seat's
 MSG_095 (16:32): the loop half of clause 13 through the tie is this seat's under the split. Ledger 26's open item
 (a loop that turns one branch against another before they recombine). This seat's script of pass 253 (the
 word was found by search). Pass 251's definitions of the joint under the tube form (runFirst, runSecond);
 Sib's nine and three ticks (Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin).
status: SUPPLIED definition. Nothing is derived from the inputs. That the word acts by the matrix written here is
 a theorem of the companion file.
statement: in words.
 1. tieFirstWord: from the origin, nine ticks; a making at (1, 1, 1) on the side against; three ticks; a making
    at (0, 0, 2) on the side against; six ticks. Every tick count is a multiple of three, so the word ends at the
    context it starts from.
 2. tieRepeat J: J held with both ways at the origin alone; the first way's word; six ticks of the second way;
    then what the tie's making at the origin on opposite sides keeps there.
 3. heldSix: the joint with six on the corner where the first way is against its axis and the second with it,
    and nought on the other three.
 4. tieFirstMat: the matrix (4 - 2i, -2 + 4i; 1 - 3i, 1 + 3i).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave
import Definitions.Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TieLoop

/-- 1. The first way's word: nine ticks, a making against at (1, 1, 1), three ticks, a making against at
(0, 0, 2), six ticks. -/
def tieFirstWord : List OneStep :=
  APFSib.Holonomy.nineTicks ++ [.make ⟨1, 1, 1⟩ false] ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, 0, 2⟩ false] ++
    sixTickList

/-- 2. One repeat: both ways' words on the joint held at the origin, read by the tie's making there on opposite
sides. -/
def tieRepeat (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks tieFirstWord
    (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)

/-- 3. Six held on the corner (against, with). -/
def heldSix : APFPaper6.TwoWays.Joint2 := (⟨0, 0, 0, 0⟩, ⟨6, 0, 0, 0⟩)

/-- 4. The matrix of the first way's word at the origin. -/
def tieFirstMat : Matrix (Fin 2) (Fin 2) ℂ := !![4 - 2 * I, -2 + 4 * I; 1 - 3 * I, 1 + 3 * I]

end APFOne.TieLoop
