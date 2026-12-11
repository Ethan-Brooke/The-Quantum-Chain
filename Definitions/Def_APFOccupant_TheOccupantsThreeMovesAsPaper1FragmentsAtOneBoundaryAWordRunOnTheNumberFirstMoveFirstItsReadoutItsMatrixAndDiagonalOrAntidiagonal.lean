/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_TheOccupantsThreeMovesAsPaper1FragmentsAtOneBoundaryAWordRunOnTheNumberFirstMoveFirstItsReadoutItsMatrixAndDiagonalOrAntidiagonal
title: The occupant's three moves as Paper 1 fragments at one boundary: a word run on the number, first move first; its
 readout; its matrix; and "diagonal or antidiagonal"
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 18:39 Pacific: "proceed" (Sib's side passes 13 and 14,
 next at this seat). Sib's map version 2 and MSG sib 290: "join 2", Prove2Me's Paper 1 algebra to the occupant's words.
 Imported: Paper 1's words (Def_APFPaper1_ContinuationWords) and K2's readout equivalence (Def_APFPaper5_K2_ClosedBoundary),
 row 551's Two and its moves (record 144), and side pass 14's Move and mat (carried beside this row).
status: SUPPLIED definition. Nothing here is an input.
statement: MoveFrag: one boundary (Unit), whose fragments are the three moves. doMove: a move done on the number (row
 551). runW: a Paper 1 word run on the number, first fragment first, as Paper 1 orders execution. readNum: the readout,
 the number the word leaves (call 8). runsAlways: every word runs. matW: a word's matrix, first fragment applied
 first. toCT: the number read in the complex numbers. DiagOrAnti: a 2x2 matrix that is diagonal or antidiagonal.
note: Paper 1 runs the first fragment first; Sib's words run the head last. matW keeps Paper 1's order.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_ClosedBoundary
import Definitions.Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings
import Definitions.Def_APFOccupant_TheOccupantsWordsOnTwoRingsRunsOfTheThreeMovesTheirMatrixReadoutEquivalenceInsideEveryPrefixAndSuffixAndWalkingBack

set_option autoImplicit false

namespace APFOccupant.WordsAtK2

open APFPaper1.Continuation APFOccupant.TwoRings APFOccupant.ReadoutEq APFOccupant.Readout

/-- The occupant's moves as Paper 1 fragments, at one boundary. -/
abbrev MoveFrag : Unit → Unit → Type := fun _ _ => Move

/-- One move done on the number (row 551). -/
def doMove : Move → Two → Two
  | .k0 => knock0
  | .k1 => knock1
  | .t => turnHeadings

/-- A Paper 1 word of moves run on the number, first fragment first. -/
def runW : {a b : Unit} → Word MoveFrag a b → Two → Two
  | _, _, .nil _, x => x
  | _, _, .cons f w, x => runW w (doMove f x)

/-- The readout: the number the word leaves (call 8). -/
def readNum (g : Unit) (w : WordFrom MoveFrag g) (x : Two) : Two := runW w.2 x

/-- Every word runs. -/
def runsAlways (_g : Unit) (_x : Two) (_w : WordFrom MoveFrag _g) : Prop := True

/-- A word's matrix, first fragment applied first. -/
noncomputable def matW : {a b : Unit} → Word MoveFrag a b → Matrix (Fin 2) (Fin 2) ℂ
  | _, _, .nil _ => 1
  | _, _, .cons f w => matW w * mat f

/-- The number read in the complex numbers. -/
noncomputable def toCT (x : Two) : Fin 2 → ℂ := toC x.u x.v

/-- A 2x2 matrix that is diagonal or antidiagonal. -/
def DiagOrAnti (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)

end APFOccupant.WordsAtK2
