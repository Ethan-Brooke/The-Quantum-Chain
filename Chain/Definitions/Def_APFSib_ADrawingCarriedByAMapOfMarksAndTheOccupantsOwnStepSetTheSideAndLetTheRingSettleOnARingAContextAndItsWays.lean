/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_ADrawingCarriedByAMapOfMarksAndTheOccupantsOwnStepSetTheSideAndLetTheRingSettleOnARingAContextAndItsWays
title: A drawing carried by a map of marks; and the occupant's own step (set the side, let the ring settle) on a
 ring, on a context, and on its ways
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 21:48 ("Fam side"), a direction to push the families' open step (Sib 431's
 P1′). Not a ruling. Used: the master's side-and-ring St, knock and settle with eightStep (the knock is the side
 turned over and the ring settled on it), CtxN and WayN (row 525), Drawing (row 517).
status: DEFINITIONS. Four.
statement: in words.
 1. (carry) A drawing carried by a map of marks: at each mark, the sum of what the drawing has at the marks the map
    sends there.
 2. (ownStep) The occupant's own step on a side-and-ring: set the side to a, and let the ring settle on it, as the
    knock does with the side turned over. With a the side turned over it is the knock.
 3. (ownStepCtx) The own step on a context: each ring set to its own side and settled.
 4. (ownStepWay) What the own step does to a way on a held ring: a way whose two outputs agree sits on the side
    true and the others on the side false; where the side set is the way's own, the way stays; otherwise it is
    knocked, mark 3 reading mark 7 turned over and mark 7 reading mark 3.
note: Item 4 is a formula; that it is what the own step does on held rings is a theorem of the companion file, by
 finite check. ownStep is this seat's name for the step the knock and the protocols already take (set a side,
 settle); it is not a ruling that every step of the occupant is one. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OwnSteps

open APFOriented APFPaper5.K1.SideAndRing APFOccupant.AnyRings

/-- 1. A drawing carried by a map of marks. -/
def carry {X : Type*} [Fintype X] [DecidableEq X] (φ : X → X) (c : Drawing X) : Drawing X :=
  fun y => ∑ x, if φ x = y then c x else 0

/-- 2. The occupant's own step on a side-and-ring: set the side, let the ring settle on it. -/
def ownStep (a : Bool) (z : St) : St := (a, LawsOfForm.settle LawsOfForm.eightStep a 4 z.2)

variable {n : ℕ}

/-- 3. The own step on a context: each ring set to its own side and settled. -/
def ownStepCtx (ins : Fin n → Bool) (c : CtxN n) : CtxN n := fun k => ownStep (ins k) (c k)

/-- 4. What the own step does to a way on a held ring. -/
def ownStepWay (ins : Fin n → Bool) (v : WayN n) : WayN n :=
  if ins v.1 = (v.2.1 == v.2.2) then v else (v.1, !v.2.2, v.2.1)

end APFSib.MobiusOccupant.OwnSteps
