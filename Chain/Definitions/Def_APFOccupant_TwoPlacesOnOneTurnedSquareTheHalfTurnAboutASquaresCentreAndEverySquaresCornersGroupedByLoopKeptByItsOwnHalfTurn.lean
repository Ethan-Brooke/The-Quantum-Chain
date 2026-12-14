/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TwoPlacesOnOneTurnedSquareTheHalfTurnAboutASquaresCentreAndEverySquaresCornersGroupedByLoopKeptByItsOwnHalfTurn
title: Two places on one turned square; the half turn about a square's centre; and every square's corners, grouped by
 loop, kept by its own half turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 10:30 Pacific: "b", to this seat's question of 10:29:
 rule pass 610's premise, or keep looking for a reason the counts have a symmetry the run lacks. Pass 615: the run
 carries no quarter turn of the plane. This seat's check of 10:33 (scr616/local3.py, not a tree file): on the tori of
 side 4, 6 and 8, of the 12, 28 and 60 patterns with one turned square at every place, exactly the 4 tube arrays have
 no square meeting three loops. Row 495 (corner, the plane's squares, tubeArray); passes 609 and 610.
status: SUPPLIED. Typing choices of this seat, named below. Nothing here is an input.
statement: definitions only, and no claim.
 1. SameLoop S v w: the places v and w are corners of one square of S.
 2. halfAbout q v: the place v turned half way round the centre of the square q.
 3. KeptByEachSquaresHalfTurn S: for every square q of the plane, two of its corners lie on one loop just when their
    images under q's own half turn do. Said square by square, it is twice round, held at every square.
note: A local condition: each square is asked about its own four corners only. No turn of the whole world is asked.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTilingUnderHASquareOfTheGridByItsLowerLeftCornerACornerTheGridsTurnsAndMovesOnPlacesAndSquaresKAndHAndTheTubeArray

set_option autoImplicit false

namespace APFOccupant.LocalHalfTurn

open APFOne.TilingUnderH

/-- 1. The places `v` and `w` are corners of one square of `S`. -/
def SameLoop (S : Set (ℤ × ℤ)) (v w : ℤ × ℤ) : Prop := ∃ s ∈ S, corner v s ∧ corner w s

/-- 2. The place `v` turned half way round the centre of the square `q`. -/
def halfAbout (q v : ℤ × ℤ) : ℤ × ℤ := (2 * q.1 + 1 - v.1, 2 * q.2 + 1 - v.2)

/-- 3. Every square's corners, grouped by loop, are kept by its own half turn. -/
def KeptByEachSquaresHalfTurn (S : Set (ℤ × ℤ)) : Prop :=
  ∀ q v w : ℤ × ℤ, corner v q → corner w q →
    (SameLoop S v w ↔ SameLoop S (halfAbout q v) (halfAbout q w))

end APFOccupant.LocalHalfTurn
