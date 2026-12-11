/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTiesUndoingWordAtTheOriginUnderTheTubeFormTwoSegmentsEachAFirstWaysWordSixTicksOfTheSecondAndThePairMakingAndTheirMatrices
title: The tie's undoing word at the origin under the tube form. Two first-way words from the origin; a segment, each such word on the joint held at the origin, six ticks of the second way and the tie's making there on opposite sides; the undoing word, one segment and then the other; and the matrices by which the two first-way words act at the origin
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 18:53 Pacific: "Lets pivot to buttoning these up - can you formalize this plan with
 the sib and get to work?" Amendment D to THE ONE PLAN (18:58), item D2. This seat's script of pass 254 (the
 words were found by search, with two tie makings and segments of up to twelve ticks). Pass 253's definitions of
 the tie's loop (tieFirstWord, tieRepeat); Sib's nine and three ticks.
status: SUPPLIED definition. Nothing is derived from the inputs. That the words act by the matrices written here,
 and that the undoing word undoes the tie's repeat, are theorems of the companion file.
statement: in words.
 1. undoFirstA: three ticks; a making at (-1, -1, -1) on the side against; nine ticks; a making at (0, 2, -4) on
    the side against; twelve ticks. undoFirstB: twelve ticks; a making at (0, -2, -2) on the side against; six
    ticks; a making at the origin on the side with; six ticks. Every tick count is a multiple of three.
 2. tieSegment l J: J held with both ways at the origin alone; the first way's word l; six ticks of the second
    way; then what the tie's making at the origin on opposite sides keeps there. The tie's repeat is the segment
    of pass 253's word.
 3. tieUndo J: the segment of undoFirstB, then the segment of undoFirstA.
 4. undoMatA: (-2 + 4i, 4 + 2i; 2 + 4i, 4 - 2i). undoMatB: (-16 + 16i, -16i; -16i, 8 + 8i).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesLoopUnderTheTubeFormTheFirstWaysWordWithTwoMakingsTheRepeatClosedByThePairMakingOnOppositeSidesAndSixHeld

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TieUndo

/-- 1. The first way's word of the undoing word's second segment: three ticks, a making against at
(-1, -1, -1), nine ticks, a making against at (0, 2, -4), twelve ticks. -/
def undoFirstA : List OneStep :=
  APFSib.Holonomy.threeTicks ++ [.make ⟨-1, -1, -1⟩ false] ++ APFSib.Holonomy.nineTicks ++
    [.make ⟨0, 2, -4⟩ false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks

/-- 1. The first way's word of the undoing word's first segment: twelve ticks, a making against at (0, -2, -2),
six ticks, a making with at the origin, six ticks. -/
def undoFirstB : List OneStep :=
  APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make ⟨0, -2, -2⟩ false] ++ sixTickList ++
    [.make ⟨0, 0, 0⟩ true] ++ sixTickList

/-- 2. One segment: a first-way word on the joint held at the origin, six ticks of the second way, and the tie's
making there on opposite sides. -/
def tieSegment (l : List OneStep) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l
    (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ J)) ⟨0, 0, 0⟩ ⟨0, 0, 0⟩)

/-- 3. The undoing word: the segment of `undoFirstB`, then the segment of `undoFirstA`. -/
def tieUndo (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 := tieSegment undoFirstA (tieSegment undoFirstB J)

/-- 4. The matrices by which the two first-way words act at the origin. -/
def undoMatA : Matrix (Fin 2) (Fin 2) ℂ := !![-2 + 4 * I, 4 + 2 * I; 2 + 4 * I, 4 - 2 * I]

/-- 4. The second. -/
def undoMatB : Matrix (Fin 2) (Fin 2) ℂ := !![-16 + 16 * I, -16 * I; -16 * I, 8 + 8 * I]

end APFOne.TieUndo
