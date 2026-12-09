/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTiesLoopAtEveryPlaceUnderTheTubeFormTheWordAtEachPlaceItsMatrixTheRepeatTheSignAndSixHeld
title: The tie's loop at every place under the tube form. At a place with an even first coordinate, the first way's word of row 64 moved there; at an odd first coordinate, its mirror, with makings with the axis one step back on every axis and two back along the third; the matrices by which the word acts at the class places (1, 0, 0), (0, 1, 0) and (1, 1, 0), and by class at every place; one repeat at a place, closed by the tie's making there on opposite sides; a sign by the parity of the second coordinate; and six held on the corner the repeat leaves as a branch
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 17:58 Pacific: "You pick - proceed". This seat's NOTE_builder_pass255 (the tie at
 every place, next) and its scripts of passes 253 and 255. Row 64's definitions (tieFirstWord, tieFirstMat);
 pass 251's definitions (sixTickList, runFirst, runSecond, byClass); pass 249's (vadd, classOf).
status: SUPPLIED definition. Nothing is derived from the inputs. That the word acts by the matrices written here is
 a theorem of the companion file.
statement: in words.
 1. tieWordAt p: nine ticks; a making at p + (1, 1, 1) on the side against; three ticks; a making at p + (0, 0, 2)
    on the side against; six ticks, where p's first coordinate is even. Where it is odd: the makings are at
    p + (-1, -1, -1) and p + (0, 0, -2), on the side with.
 2. tieM10, tieM01, tieM11: the matrices (-1 - 3i, -1 + 3i; -4 - 2i, 2 + 4i), (2 + 4i, -4 - 2i; -1 + 3i, -1 - 3i)
    and (1 + 3i, 1 - 3i; -2 + 4i, 4 - 2i). tieMatAt p: row 64's matrix or one of these, by p's class.
 3. tieRepeatAt p J: J held with both ways at p alone; the first way's word at p; six ticks of the second way; what
    the tie's making at p on opposite sides keeps there.
 4. tieSign p: one where p's second coordinate is even, minus one where it is odd.
 5. heldSixAt p: six on the corner (against, with) where p's first coordinate is even, and on (with, against)
    where it is odd, nought on the other three.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesLoopUnderTheTubeFormTheFirstWaysWordWithTwoMakingsTheRepeatClosedByThePairMakingOnOppositeSidesAndSixHeld

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm Matrix Complex APFSib.Place
  APFOne.TubeJoint

namespace APFOne.TieEvery
/-- 1. The first way's word of the tie at a place. -/
def tieWordAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, 1, 1⟩) false] ++ APFSib.Holonomy.threeTicks ++
      [.make (vadd p ⟨0, 0, 2⟩) false] ++ sixTickList
  else
    APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, -1, -1⟩) true] ++ APFSib.Holonomy.threeTicks ++
      [.make (vadd p ⟨0, 0, -2⟩) true] ++ sixTickList

/-- 2. The word's matrix at (1, 0, 0). -/
def tieM10 : Matrix (Fin 2) (Fin 2) ℂ := !![-1 - 3 * I, -1 + 3 * I; -4 - 2 * I, 2 + 4 * I]
/-- 2. The word's matrix at (0, 1, 0). -/
def tieM01 : Matrix (Fin 2) (Fin 2) ℂ := !![2 + 4 * I, -4 - 2 * I; -1 + 3 * I, -1 - 3 * I]
/-- 2. The word's matrix at (1, 1, 0). -/
def tieM11 : Matrix (Fin 2) (Fin 2) ℂ := !![1 + 3 * I, 1 - 3 * I; -2 + 4 * I, 4 - 2 * I]

/-- 2. The word's matrix by class. -/
def tieMatAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TieLoop.tieFirstMat tieM10 tieM01 tieM11 p

/-- 3. One repeat at a place. -/
def tieRepeatAt (p : V3) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks (tieWordAt p)
    (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)

/-- 4. The sign by the second coordinate. -/
def tieSign (p : V3) : ℂ := if p.y % 2 = 0 then 1 else -1

/-- 5. Six held on a corner by the first coordinate. -/
def heldSixAt (p : V3) : APFPaper6.TwoWays.Joint2 :=
  if p.x % 2 = 0 then (⟨0, 0, 0, 0⟩, ⟨6, 0, 0, 0⟩) else (⟨0, 0, 6, 0⟩, ⟨0, 0, 0, 0⟩)

end APFOne.TieEvery
