/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheReverseOfAHeadingOfPaper6sGridAndTheDrawingOfARunOfHeadings
title: The reverse of a heading of Paper 6's grid, and the drawing of a run of headings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 22:27 ("Yes"), to Sib's offer of 22:18 to check call G against the grid world
 as Paper 6 has it. A direction, not a ruling. Used: the master's Heading, headVec and stepTo3 (Paper 6's grid with
 three directions, APFPaper6.TurnRule3), Drawing (row 517).
status: DEFINITIONS. Two.
statement: in words.
 1. (revHeading) The reverse of a heading: along an axis to against it, and back.
 2. (headingDrawing) The drawing of a run of headings: each heading drawn as often as the run takes it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_PairsOfWays3
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

namespace APFSib.MobiusOccupant.PaperSixGrid

open APFPaper6.TurnRule3 APFOriented

/-- 1. The reverse of a heading. -/
def revHeading : Heading → Heading
  | .px => .mx
  | .mx => .px
  | .py => .my
  | .my => .py
  | .pz => .mz
  | .mz => .pz

/-- 2. The drawing of a run of headings. -/
def headingDrawing (w : List Heading) : Drawing Heading := fun h => (w.count h : ℤ)

end APFSib.MobiusOccupant.PaperSixGrid
