/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTiesUndoingWordAtEveryPlaceUnderTheTubeFormTwoFirstWaysWordsByClassTheSegmentAtAPlaceAndTheirMatricesAndFactor
title: The tie's undoing word at every place under the tube form. Two first-way words at each place, chosen by the place's class and made relative to the place; a segment at a place; the undoing word at a place; the matrices by which the two words act at the class places; and the factor by class
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 18:53 Pacific: "Lets pivot to buttoning these up - can you formalize this plan with
 the sib and get to work?" Amendment D to THE ONE PLAN (18:58), item D2b, as queued in this seat's note of passes 259
 and 260. This seat's search of this pass (words of 48 ticks with two makings in each segment, found at each class
 and checked by the full joint walk at six places of each class). Pass 260's words at the class (0, 0); row 68's tie
 at every place (tieWordAt, tieRepeatAt).
status: SUPPLIED definition. Nothing is derived from the inputs. That the words act by the matrices written here,
 and that the undoing word undoes the tie's repeat at every place, are theorems of the companion file.
statement: in words.
 1. undoAAt p and undoBAt p: at a place of the class (0, 0), pass 260's two words moved to the place; at the other
    three classes, words of three blocks of ticks (three, six, nine or twelve) with a making between them, at places
    and sides fixed relative to the place.
 2. tieSegmentAt p l J: J held with both ways at p alone; the first way's word l; six ticks of the second way; then
    what the tie's making at p on opposite sides keeps there. Row 68's repeat at p is the segment of its word.
 3. tieUndoAt p J: the segment of undoBAt p, then the segment of undoAAt p.
 4. The matrices of the two words at the class places (1, 0, 0), (0, 1, 0) and (1, 1, 0).
 5. undoMatAAt p and undoMatBAt p: the matrices by class, pass 260's at the class (0, 0).
 6. undoFactorAt p: minus 10240 at the class (0, 0), 5120 at (1, 0) and (0, 1), minus 5120 at (1, 1).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTiesUndoingWordAtTheOriginUnderTheTubeFormTwoSegmentsEachAFirstWaysWordSixTicksOfTheSecondAndThePairMakingAndTheirMatrices
import Definitions.Def_APFOne_TheTiesLoopAtEveryPlaceUnderTheTubeFormTheWordAtEachPlaceItsMatrixTheRepeatTheSignAndSixHeld

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TieUndoEvery

/-- 1. The first-way word of the undoing word's second segment at a place, by its class. -/
def undoAAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    (if p.y % 2 = 0 then
      APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨-1, -1, -1⟩) false] ++ APFSib.Holonomy.nineTicks ++
        [.make (vadd p ⟨0, 2, -4⟩) false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks
    else
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, 3, 3⟩) false] ++ APFSib.Holonomy.threeTicks ++
        [.make (vadd p ⟨0, 4, 4⟩) true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks)
  else
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, -3, 3⟩) true] ++ APFSib.Holonomy.threeTicks ++
        [.make (vadd p ⟨0, -4, 4⟩) false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks
    else
      sixTickList ++ [.make (vadd p ⟨0, -2, 2⟩) true] ++ sixTickList ++
        [.make (vadd p ⟨0, -2, 4⟩) true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks)

/-- 1. The first-way word of the undoing word's first segment at a place, by its class. -/
def undoBAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, -2, -2⟩) false] ++ sixTickList ++
        [.make (vadd p ⟨0, 0, 0⟩) true] ++ sixTickList
    else
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, 0, 2⟩) true] ++
        APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨-1, -1, 3⟩) false] ++ APFSib.Holonomy.nineTicks)
  else
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, 0, 2⟩) false] ++
        APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨1, 1, 3⟩) true] ++ APFSib.Holonomy.nineTicks
    else
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, 2, 2⟩) true] ++
        APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨1, 3, 3⟩) true] ++ APFSib.Holonomy.nineTicks)

/-- 2. One segment at a place: a first-way word on the joint held there, six ticks of the second way, and the
tie's making there on opposite sides. -/
def tieSegmentAt (p : V3) (l : List OneStep) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks sixTickList (runFirst tubeFormLinks l
    (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)

/-- 3. The undoing word at a place: the segment of `undoBAt`, then the segment of `undoAAt`. -/
def tieUndoAt (p : V3) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  tieSegmentAt p (undoAAt p) (tieSegmentAt p (undoBAt p) J)

/-- 4. The matrices of the two first-way words at the class places (1, 0, 0), (0, 1, 0) and (1, 1, 0). -/
def undoA10 : Matrix (Fin 2) (Fin 2) ℂ := !![-3 - I, -1 + 3 * I; -3 + I, 1 + 3 * I]
/-- 4. -/
def undoB10 : Matrix (Fin 2) (Fin 2) ℂ := !![-8, 8 + 8 * I; -8 + 8 * I, 16]
/-- 4. -/
def undoA01 : Matrix (Fin 2) (Fin 2) ℂ := !![1 + 3 * I, -3 + I; -1 + 3 * I, -3 - I]
/-- 4. -/
def undoB01 : Matrix (Fin 2) (Fin 2) ℂ := !![16, -8 + 8 * I; 8 + 8 * I, -8]
/-- 4. -/
def undoA11 : Matrix (Fin 2) (Fin 2) ℂ := !![6 + 2 * I, 2 - 6 * I; 2 + 6 * I, 6 - 2 * I]
/-- 4. -/
def undoB11 : Matrix (Fin 2) (Fin 2) ℂ := !![4, -4 - 4 * I; 4 + 4 * I, -8 * I]

/-- 5. The two words' matrices by class. -/
def undoMatAAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TieUndo.undoMatA undoA10 undoA01 undoA11 p
/-- 5. -/
def undoMatBAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TieUndo.undoMatB undoB10 undoB01 undoB11 p

/-- 6. The factor by class. -/
def undoFactorAt (p : V3) : ℂ := byClass (-10240) 5120 5120 (-5120) p

end APFOne.TieUndoEvery
