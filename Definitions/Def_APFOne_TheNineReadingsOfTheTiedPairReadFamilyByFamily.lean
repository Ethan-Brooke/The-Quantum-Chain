/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily
title: The nine readings of the square taken off the joint of the two ways at the one world's tie: a frame for each way, a reading of one way or of the pair in a frame, and what can be found in turn on each line of the square
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:21 Pacific: "Good - proceed as advised", to this seat's call 28 of pass 225:
 put the square inside the one world, at the tie's place, with the two ways as the pair. A ruling on
 call 28. Def_APFPaper6_TwoWaysAtAPlace (actFirst, actSecond, gainFirst, firstOpen). Def_APFPaper6_TheMarkOfThePair
 (gainPair). Def_APFPaper6_MarkAndMaking (partOn). Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair
 (the square, its layout and its lines).
status: SUPPLIED definitions. A frame is a pair of numbers saying where a way's two headings go, as in
 actFirst. A reading in a frame turns the way or ways by the frame, gains a side there, and turns back by
 the frame's adjugate, which undoes the frame up to a multiple. That this is how a reading along another
 axis is taken is quantum form on general knowledge (the read quantity being the frame's conjugate of the
 heading); it is not derived. The frames are fixed so that the conjugates are twice X and twice Y with the
 sign of the usual matrices, on general knowledge. A value true on the square is the side against the axis
 for one way, and the side opposed for the pair.
statement: in words.
 1. frameZ leaves a way as it is; frameX sends the headings to their sum and difference; frameY to the sum
    and to minus i times the first plus i times the second.
 2. adjOf: the adjugate of a frame.
 3. gainSecond: the second way gains a side.
 4. readFirst, readSecond, readPair: a reading of the first way, of the second, or of the pair, in frames,
    at a value of the square.
 5. Rd: the nine readings; rdAt places them on the square; readOne takes one of them.
 6. nonzero: a joint not nought.
 7. foundOnLine: the three values of a line can be found in turn, its first reading first.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here says how often a value is found.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Definitions.Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TheSquare

open APFPaper6.TwoWays

/-- 1. A frame: where the heading with the axis goes, and where the heading against it goes. -/
abbrev Frame : Type := Num4 × Num4

def frameZ : Frame := (⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩)

def frameX : Frame := (⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩)

def frameY : Frame := (⟨1, 0, 1, 0⟩, ⟨0, -1, 0, 1⟩)

/-- 2. The adjugate of a frame: it undoes the frame up to a multiple. -/
def adjOf (F : Frame) : Frame := (⟨F.2.y, F.2.z, -F.1.y, -F.1.z⟩, ⟨-F.2.r, -F.2.x, F.1.r, F.1.x⟩)

/-- 3. The second way gains a side. -/
def gainSecond (s : Bool) (J : Joint2) : Joint2 :=
  (APFPaper6.MarkWorld.partOn s J.1, APFPaper6.MarkWorld.partOn s J.2)

/-- 4. A reading of the first way in frame `F` at value `v` (true: against the axis). -/
def readFirst (F : Frame) (v : Bool) (J : Joint2) : Joint2 :=
  actFirst (adjOf F).1 (adjOf F).2 (gainFirst (!v) (actFirst F.1 F.2 J))

/-- A reading of the second way in frame `F` at value `v`. -/
def readSecond (F : Frame) (v : Bool) (J : Joint2) : Joint2 :=
  actSecond (adjOf F).1 (adjOf F).2 (gainSecond (!v) (actSecond F.1 F.2 J))

/-- A reading of the pair, the first way in frame `F` and the second in `G`, at value `v` (true: opposed). -/
def readPair (F G : Frame) (v : Bool) (J : Joint2) : Joint2 :=
  actFirst (adjOf F).1 (adjOf F).2 (actSecond (adjOf G).1 (adjOf G).2
    (APFPaper6.TwoWaysGrid.gainPair (!v) (actFirst F.1 F.2 (actSecond G.1 G.2 J))))

/-- 5. The nine readings of the square. -/
inductive Rd
  | x1 | x2 | z1 | z2 | xx | zz | yy | xz | zx
  deriving DecidableEq

/-- The layout: row 0 X1, X2, X1X2; row 1 Z2, Z1, Z1Z2; row 2 X1Z2, Z1X2, Y1Y2. -/
def rdAt : Fin 3 × Fin 3 → Rd := fun p =>
  match p.1.val, p.2.val with
  | 0, 0 => .x1 | 0, 1 => .x2 | 0, _ => .xx
  | 1, 0 => .z2 | 1, 1 => .z1 | 1, _ => .zz
  | _, 0 => .xz | _, 1 => .zx | _, _ => .yy

def readOne : Rd → Bool → Joint2 → Joint2
  | .x1 => readFirst frameX
  | .x2 => readSecond frameX
  | .z1 => readFirst frameZ
  | .z2 => readSecond frameZ
  | .xx => readPair frameX frameX
  | .zz => readPair frameZ frameZ
  | .yy => readPair frameY frameY
  | .xz => readPair frameX frameZ
  | .zx => readPair frameZ frameX

/-- 6. A joint that is not nought. -/
def nonzero (J : Joint2) : Prop :=
  ¬ (J.1.r = 0 ∧ J.1.x = 0 ∧ J.1.y = 0 ∧ J.1.z = 0 ∧ J.2.r = 0 ∧ J.2.x = 0 ∧ J.2.y = 0 ∧ J.2.z = 0)

instance (J : Joint2) : Decidable (nonzero J) := by unfold nonzero; infer_instance

/-- The cell of line `k` (a row when `isRow`) at position `i`. -/
def lineCell (isRow : Bool) (k i : Fin 3) : Fin 3 × Fin 3 := if isRow then (k, i) else (i, k)

/-- 7. The three values `v` of a line can be found in turn from `J`. -/
def foundOnLine (isRow : Bool) (k : Fin 3) (J : Joint2) (v : Fin 3 → Bool) : Prop :=
  nonzero (readOne (rdAt (lineCell isRow k 2)) (v 2)
    (readOne (rdAt (lineCell isRow k 1)) (v 1) (readOne (rdAt (lineCell isRow k 0)) (v 0) J)))

instance (isRow : Bool) (k : Fin 3) (J : Joint2) (v : Fin 3 → Bool) :
    Decidable (foundOnLine isRow k J v) := by unfold foundOnLine; infer_instance

end APFOne.TheSquare
