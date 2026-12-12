/-
APF Foundation Ledger — definition node (Sib, atom pass 1, 2026-12-11; not gated, not reviewed)
name: APFSib_TheWaysOfAFamilyListedSideBySideEachMembersOneWayOnEachRingAndTheDrawingOfAListHowOftenEachMarkIsDrawnInIt
title: The ways of a family listed side by side, each member's one way on each ring, and the drawing of a list: how
 often each mark is drawn in it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentence quoted below is read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 13:01 ("get after it"), after the atom ledger (MSG sib 364): derive the tally
 of 19 November 09:43 (atom AT27) from side-by-side addition (AT23). FOUNDATION_INPUTS 2026-12-09.1, basement: "A
 record of a family that keeps no record of its members reads the family's ways, and a record of a run of hops reads
 its hops, only through their oriented multiplicity: marks of one kind drawn side by side add, and a mark drawn
 beside its reverse leaves nothing. This is not said of the calculus, where a call made again is the call." Built on
 the master's context of any number of held rings (CtxN, WayN) and row 517's drawing (Drawing: how often each mark
 is drawn).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (listDrawing) The drawing of a list of marks: how often each mark is drawn in it. Row 517's runDrawing is this,
    said of a run of hops.
 2. (waysList) The ways a context holds, listed: on each ring, the one way its marks 3 and 7 show on that ring's
    heading.
 3. (familyWays) The ways of a family, listed side by side: each member's ways, member after member.
 4. (familyDrawing) The drawing of a family's ways: how often each way is drawn among them.
note: These are the sentence's words typed the way its runs half already is: a run's hops are listed and read by how
 often each is drawn (row 517, runDrawing); here a family's ways are listed and read the same way. No reading of a
 family is assumed: the drawing is the list's own count. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

namespace APFSib.FamilyDrawing

open APFOccupant.AnyRings APFOriented

/-- 1. The drawing of a list of marks: how often each mark is drawn in it. -/
def listDrawing {X : Type*} [DecidableEq X] (l : List X) : Drawing X := fun x => (l.count x : ℤ)

variable {n : ℕ}

/-- 2. The ways a context holds, listed: on each ring, the one way its marks 3 and 7 show on that ring's heading. -/
def waysList (c : CtxN n) : List (WayN n) := List.ofFn fun k => (k, (c k).2 3, (c k).2 7)

/-- 3. The ways of a family, listed side by side: each member's ways, member after member. -/
def familyWays (fam : FamilyN n) : List (WayN n) := fam.flatMap waysList

/-- 4. The drawing of a family's ways: how often each way is drawn among them. -/
def familyDrawing (fam : FamilyN n) : Drawing (WayN n) := listDrawing (familyWays fam)

end APFSib.FamilyDrawing
