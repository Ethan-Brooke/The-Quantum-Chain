/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_TwoHeldRingsNumbersAsTheNumberOfAPlaceOfTheGridWorldWhatAFamilyOfContextsPutsAtAPlaceTheGridsTurnReadOnTheRingsAndAKnockOfOneRing
title: Two held rings' numbers as the number of a place of the grid world; what a family of contexts puts at a place;
 the grid's turn read on the rings; and a knock of one ring
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 07:18: "Let's figure this out we are close how our rings related to fields?",
 and 07:19: "Think about the filings left behind by the influence of a magnetic field… Gosh, those look like rings".
 Used: the master's context of any number of held rings and its number, one Gaussian number for each ring
 (APFOccupant.AnyRings: WayN, CtxN, FamilyN, tallyN, numN; record 140); the master's reading of two modulators as
 the number of a place (APFMark.Inside.numOfTwo, 26 November: the first's two outputs on the first heading, the
 second's on the second); the grid world (APFPaper6.MarkGrid.onlyAt; APFPaper6.MarkWorld.relay).
status: SUPPLIED definitions. A reading, by the shape of numOfTwo. Nothing here is an input.
statement: in words.
 1. (quarter) The Gaussian number i: a quarter turn.
 2. (placeNum) Two rings' numbers as the number of a place: the first ring's on the first heading, the second's on
    the second.
 3. (ringsOf) A place's number as two rings' numbers.
 4. (famAt) What a family of contexts of two rings puts at a place of the grid: its tally's number, there and
    nowhere else.
 5. (turnRings) The grid's turn onto the next axis, read on the two rings: the first ring's number plus i times the
    second's, and the first's less i times the second's.
 6. (knockedAt) A tally with one ring's ways knocked, as the master's knockedN knocks every ring's.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RingsAsFields

open APFPaper6.TurnRule3 APFOccupant.AnyRings

/-- 1. The Gaussian number i: a quarter turn. -/
def quarter : GaussianInt := ⟨0, 1⟩

/-- 2. Two rings' numbers as the number of a place: the first ring's on the first heading, the second's on the
second. -/
def placeNum (w : Fin 2 → GaussianInt) : Num4 := ⟨(w 0).re, (w 0).im, (w 1).re, (w 1).im⟩

/-- 3. A place's number as two rings' numbers. -/
def ringsOf (q : Num4) : Fin 2 → GaussianInt := ![⟨q.r, q.x⟩, ⟨q.y, q.z⟩]

/-- 4. What a family of contexts of two rings puts at a place of the grid: its tally's number, there and nowhere
else. -/
def famAt (p : V3) (fam : FamilyN 2) : V3 → Num4 := APFPaper6.MarkGrid.onlyAt p (placeNum (numN (tallyN fam)))

/-- 5. The grid's turn onto the next axis, read on the two rings. -/
def turnRings (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![w 0 + quarter * w 1, w 0 - quarter * w 1]

/-- 6. A tally with one ring's ways knocked: each of that ring's ways' counts moved to the way it knocks to. -/
def knockedAt {n : ℕ} (k : Fin n) (t : WayN n → ℤ) : WayN n → ℤ :=
  fun v => if v.1 = k then t (v.1, v.2.2, !v.2.1) else t v

end APFSib.MobiusOccupant.RingsAsFields
