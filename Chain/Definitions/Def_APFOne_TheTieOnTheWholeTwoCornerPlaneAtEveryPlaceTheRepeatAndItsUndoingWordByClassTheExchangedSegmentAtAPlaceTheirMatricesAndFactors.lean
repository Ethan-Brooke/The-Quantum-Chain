/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTieOnTheWholeTwoCornerPlaneAtEveryPlaceTheRepeatAndItsUndoingWordByClassTheExchangedSegmentAtAPlaceTheirMatricesAndFactors
title: The tie on the whole two-corner plane at every place under the tube form. The repeat's two first-way words and the undoing word's first second-way word at each place, chosen by the place's class and made relative to the place; the segment with the ways exchanged at a place; the repeat and the undoing word at a place; their matrices by class; and the factors
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 22:06 Pacific: "Amendment E taken as agreed by both seats (Sib's refile of 22:01).
 Proceed: Sib on E-S1, the builder on typing E-B1 at the origin and then at every place by class". Amendment E,
 item E-B1. This seat's note of 21:57 and its script (the words of each class, found by search and checked by the
 full joint simulation at 216 places). Pass 267's words at the class (0, 0). Pass 261's segment at a place
 (tieSegmentAt) and the class lookup (byClass, sixMat), used as they stand.
status: SUPPLIED definition. Nothing is derived from the inputs. That the words act by the matrices written here,
 and what the repeat and the undoing word do on the two opposite corners at every place, are theorems of the
 companion file.
statement: in words.
 1. repAAt p and repBAt p: the repeat's two first-way words at p; undoSAAt p: the undoing word's first second-way
    word at p. At a place of the class (0, 0), pass 267's words moved to the place. At the other three classes,
    words of the same shape, with makings at places and sides fixed relative to the place.
 2. swapSegmentAt p l J: J held with both ways at p alone; six ticks of the first way; the second way's word l;
    then what the tie's making at p on opposite sides keeps there.
 3. planeRepeatAt p J: the segment of repAAt p, then the segment of repBAt p. planeUndoAt p J: the exchanged
    segment of undoSAAt p, then the exchanged segment of repBAt p.
 4. The matrices of the three words at the class places (1, 0, 0), (0, 1, 0) and (1, 1, 0), and by class.
 5. planeRepMatAt p and planeUndoMatAt p: the repeat's and the undoing word's maps of the two opposite corners,
    (0, 1) then (1, 0), by class. undoScaleAt p: 40 at the classes (0, 0) and (1, 1), 5 at (1, 0) and (0, 1).
    planeFactorAt p: 262144000 and 32768000 by the same classes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTieOnTheWholeTwoCornerPlaneAtTheOriginATwoSegmentRepeatItsUndoingWordWithTheWaysExchangedAndAClosedWordAndTheirMatrices
import Definitions.Def_APFOne_TheTiesUndoingWordAtEveryPlaceUnderTheTubeFormTwoFirstWaysWordsByClassTheSegmentAtAPlaceAndTheirMatricesAndFactor

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm
  APFOne.TubeJoint

namespace APFOne.TiePlaneEvery

/-- 1. The repeat's first first-way word at a place, by its class. -/
def repAAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, 1, -3⟩) false] ++ APFSib.Holonomy.nineTicks
    else
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, -1, -3⟩) false] ++ APFSib.Holonomy.nineTicks)
  else
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, 1, -3⟩) true] ++ APFSib.Holonomy.nineTicks
    else
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, -1, 3⟩) true] ++ APFSib.Holonomy.nineTicks)

/-- 1. The repeat's second first-way word at a place, by its class; also the undoing word's second second-way
word. -/
def repBAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, 2, -2⟩) true] ++
        APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks
    else
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, -2, 2⟩) true] ++
        APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks)
  else
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, 2, -2⟩) false] ++
        APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks
    else
      APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨0, -2, -2⟩) false] ++
        APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks)

/-- 1. The undoing word's first second-way word at a place, by its class, with its closed word. -/
def undoSAAt (p : V3) : List OneStep :=
  if p.x % 2 = 0 then
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, 1, -3⟩) false] ++ APFSib.Holonomy.threeTicks ++
        [.make (vadd p ⟨2, 2, -4⟩) true] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++
        APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨1, 1, -3⟩) false] ++ APFSib.Holonomy.nineTicks
    else
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, -1, -3⟩) false] ++ APFSib.Holonomy.nineTicks ++
        [.make (vadd p ⟨0, 0, -4⟩) true] ++ APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨1, -1, -3⟩) false] ++
        APFSib.Holonomy.nineTicks)
  else
    (if p.y % 2 = 0 then
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, 1, -3⟩) true] ++ APFSib.Holonomy.nineTicks ++
        [.make (vadd p ⟨0, 0, -4⟩) false] ++ APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, 1, -3⟩) true] ++
        APFSib.Holonomy.nineTicks
    else
      APFSib.Holonomy.nineTicks ++ [.make (vadd p ⟨-1, -1, 3⟩) true] ++ APFSib.Holonomy.threeTicks ++
        [.make (vadd p ⟨-2, -2, 2⟩) false] ++ APFSib.Holonomy.nineTicks ++ APFSib.Holonomy.threeTicks ++
        APFSib.Holonomy.threeTicks ++ [.make (vadd p ⟨-1, -1, 3⟩) true] ++ APFSib.Holonomy.nineTicks)

/-- 2. A segment at a place with the ways exchanged: six ticks of the first way, the second way's word, the tie. -/
def swapSegmentAt (p : V3) (l : List OneStep) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWaysGrid.gainPair false (runSecond tubeFormLinks l (runFirst tubeFormLinks sixTickList
    (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p)

/-- 3. The repeat at a place. -/
def planeRepeatAt (p : V3) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFOne.TieUndoEvery.tieSegmentAt p (repBAt p) (APFOne.TieUndoEvery.tieSegmentAt p (repAAt p) J)

/-- 3. The undoing word at a place. -/
def planeUndoAt (p : V3) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  swapSegmentAt p (repBAt p) (swapSegmentAt p (undoSAAt p) J)

/-- 4. The three words' matrices at the class place (1, 0, 0). -/
def repA10 : Matrix (Fin 2) (Fin 2) ℂ := !![1 + 3 * I, -1 + 3 * I; 5 * I, -3 + 4 * I]
/-- 4. -/
def repB10 : Matrix (Fin 2) (Fin 2) ℂ := !![-48 - 16 * I, 32 - 32 * I; -32 - 64 * I, 64]
/-- 4. -/
def undoSA10 : Matrix (Fin 2) (Fin 2) ℂ := !![9 - 13 * I, 15 - 5 * I; 20 - 15 * I, 25]
/-- 4. At the class place (0, 1, 0). -/
def repA01 : Matrix (Fin 2) (Fin 2) ℂ := !![-3 + 4 * I, 5 * I; -1 + 3 * I, 1 + 3 * I]
/-- 4. -/
def repB01 : Matrix (Fin 2) (Fin 2) ℂ := !![64, -32 - 64 * I; 32 - 32 * I, -48 - 16 * I]
/-- 4. -/
def undoSA01 : Matrix (Fin 2) (Fin 2) ℂ := !![25, 20 - 15 * I; 15 - 5 * I, 9 - 13 * I]
/-- 4. At the class place (1, 1, 0). -/
def repA11 : Matrix (Fin 2) (Fin 2) ℂ := !![-1 + 3 * I, 1 + 3 * I; 5 * I, 3 + 4 * I]
/-- 4. -/
def repB11 : Matrix (Fin 2) (Fin 2) ℂ := !![-48 + 16 * I, 32 + 32 * I; -32 + 64 * I, 64]
/-- 4. -/
def undoSA11 : Matrix (Fin 2) (Fin 2) ℂ := !![-72 - 104 * I, -120 - 40 * I; -160 - 120 * I, -200]

/-- 4. The three words' matrices by class, pass 267's at the class (0, 0). -/
def repMatAAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TiePlane.repMatA repA10 repA01 repA11 p
/-- 4. -/
def repMatBAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TiePlane.repMatB repB10 repB01 repB11 p
/-- 4. -/
def undoMatSAAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ := byClass APFOne.TiePlane.undoMatSA undoSA10 undoSA01 undoSA11 p

/-- 5. The repeat's map of the opposite corners by class. -/
def planeRepMatAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  byClass APFOne.TiePlane.planeRepMat !![2560 * I, 0; 0, 2048 + 1536 * I] !![2048 + 1536 * I, 0; 0, 2560 * I]
    !![2560 * I, 0; 0, -2048 + 1536 * I] p

/-- 5. The undoing word's map of the opposite corners by class. -/
def planeUndoMatAt (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  byClass APFOne.TiePlane.planeUndoMat !![-12800 * I, 0; 0, 10240 - 7680 * I] !![10240 - 7680 * I, 0; 0, -12800 * I]
    !![-102400 * I, 0; 0, -81920 - 61440 * I] p

/-- 5. The positive scale of the undoing word by class. -/
def undoScaleAt (p : V3) : ℂ := byClass 40 5 5 40 p

/-- 5. The factor of the undoing word with the repeat by class. -/
def planeFactorAt (p : V3) : ℂ := byClass 262144000 32768000 32768000 262144000 p

end APFOne.TiePlaneEvery
