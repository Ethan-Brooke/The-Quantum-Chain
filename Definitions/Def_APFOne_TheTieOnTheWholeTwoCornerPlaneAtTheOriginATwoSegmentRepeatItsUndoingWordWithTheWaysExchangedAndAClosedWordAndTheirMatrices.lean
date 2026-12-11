/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTieOnTheWholeTwoCornerPlaneAtTheOriginATwoSegmentRepeatItsUndoingWordWithTheWaysExchangedAndAClosedWordAndTheirMatrices
title: The tie on the whole two-corner plane at the origin under the tube form. A repeat of two segments, each a first-way word, six ticks of the second way and the tie's making on opposite sides; an undoing word of two segments with the ways exchanged, its first second-way word carrying one closed word; and their matrices
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 22:06 Pacific: "Amendment E taken as agreed by both seats (Sib's refile of 22:01).
 Proceed: Sib on E-S1, the builder on typing E-B1 at the origin and then at every place by class". Amendment E,
 item E-B1. This seat's notes of 21:40 and 21:57 (the words found by search and checked by the full joint
 simulation). Pass 260's segment (tieSegment), used as it stands.
status: SUPPLIED definition. Nothing is derived from the inputs. That the words act by the matrices written here,
 and what the repeat and the undoing word do on the two opposite corners, are theorems of the companion file.
statement: in words.
 1. repFirstA: nine ticks; a making at (1, 1, -3) on the side against; nine ticks. repFirstB: twelve ticks; a
    making at (0, 2, -2) on the side with; twelve ticks.
 2. undoSecondA: nine ticks; a making at (1, 1, -3) on the side against; then the closed word: three ticks, a
    making at (2, 2, -4) on the side with, fifteen ticks, a making at (1, 1, -3) on the side against; then nine
    ticks. Every tick count is a multiple of three.
 3. swapSegment l J: J held with both ways at the origin alone; six ticks of the first way; the second way's word
    l; then what the tie's making at the origin on opposite sides keeps there. It is pass 260's segment with the
    two ways exchanged.
 4. planeRepeat J: the segment of repFirstA, then the segment of repFirstB. planeUndo J: the exchanged segment of
    undoSecondA, then the exchanged segment of repFirstB.
 5. The matrices by which repFirstA, repFirstB and undoSecondA act at the origin; and planeRepMat and planeUndoMat,
    the repeat's and the undoing word's matrices on the two opposite corners, (0, 1) then (1, 0).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesUndoingWordAtTheOriginUnderTheTubeFormTwoSegmentsEachAFirstWaysWordSixTicksOfTheSecondAndThePairMakingAndTheirMatrices

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TiePlane

/-- 1. The first way's word of the repeat's first segment. -/
def repFirstA : List OneStep :=
  APFSib.Holonomy.nineTicks ++ [.make ⟨1, 1, -3⟩ false] ++ APFSib.Holonomy.nineTicks

/-- 1. The first way's word of the repeat's second segment. -/
def repFirstB : List OneStep :=
  APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, 2, -2⟩ true] ++ APFSib.Holonomy.nineTicks ++
    APFSib.Holonomy.threeTicks

/-- 2. The second way's word of the undoing word's first segment, with its closed word. -/
def undoSecondA : List OneStep :=
  APFSib.Holonomy.nineTicks ++ [.make ⟨1, 1, -3⟩ false] ++ APFSib.Holonomy.threeTicks ++ [.make ⟨2, 2, -4⟩ true] ++
    APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ APFSib.Holonomy.threeTicks ++
    [.make ⟨1, 1, -3⟩ false] ++ APFSib.Holonomy.nineTicks

/-- 3. A segment with the ways exchanged: six ticks of the first way, the second way's word, the tie. -/
def swapSegment (l : List OneStep) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList
    (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)

/-- 4. The repeat: the segment of `repFirstA`, then the segment of `repFirstB`. -/
def planeRepeat (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFOne.TieUndo.tieSegment repFirstB (APFOne.TieUndo.tieSegment repFirstA J)

/-- 4. The undoing word: the exchanged segment of `undoSecondA`, then the exchanged segment of `repFirstB`. -/
def planeUndo (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  swapSegment repFirstB (swapSegment undoSecondA J)

/-- 5. The matrix of `repFirstA` at the origin. -/
def repMatA : Matrix (Fin 2) (Fin 2) ℂ := !![3 + 4 * I, 5 * I; 1 + 3 * I, -1 + 3 * I]

/-- 5. The matrix of `repFirstB` at the origin. -/
def repMatB : Matrix (Fin 2) (Fin 2) ℂ := !![64, -32 + 64 * I; 32 + 32 * I, -48 + 16 * I]

/-- 5. The matrix of `undoSecondA` at the origin. -/
def undoMatSA : Matrix (Fin 2) (Fin 2) ℂ := !![-200, -160 - 120 * I; -120 - 40 * I, -72 - 104 * I]

/-- 5. The repeat on the two opposite corners. -/
def planeRepMat : Matrix (Fin 2) (Fin 2) ℂ := !![-2048 + 1536 * I, 0; 0, 2560 * I]

/-- 5. The undoing word on the two opposite corners. -/
def planeUndoMat : Matrix (Fin 2) (Fin 2) ℂ := !![-81920 - 61440 * I, 0; 0, -102400 * I]

end APFOne.TiePlane
