/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_TheLoopSquaresAtAPlaceTheTwelveSquaresAPlaceIsACornerOfAndAsPriceForEachPlaceOneRecordForEachLoopSquareSharedAmongItsFourCorners
title: The loop squares at a place; the twelve squares a place is a corner of, by normal and two steps back; and A2's price for each place, one record for each loop square shared among its four corners
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:04 Pacific: "51 b". Call 51 of the TEE_UP of
 16:01, option (b): type K first, as A2's cheapest under H. Record 135 (a), (b) and (c): every place sees a loop
 from its own words; every place alike; A2's price one record for each loop square. Row 496: flux on the squares
 of the grid, a corner, K in space. Row 500: every place alike in space.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. loopSquaresAt f p: the squares, each named by its normal and lower corner, that have p as a corner and a
    count not nought under the flux f.
 2. cornerSq p (n, a, b): the square with normal n whose lower corner is p moved back a steps along the first
    other axis and b steps along the second (a and b nought or one). These are the twelve squares p is a corner
    of.
 3. pricePerPlace f p: A2's price at p: one record for each loop square, shared among its four corners, so a
    quarter for each loop square at p.
note: Item 3 is a reading of record 135 (c), A2's price compared for each place. Under every place alike the
 price is the same at every place, so it is also the price for each place of the whole grid. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTwentyFourProperTurnsOfTheGridOnPlacesAndOnSquaresAFluxKeptByATurnAndMoveAndEveryPlaceAlikeInSpace
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false

namespace APFOne.TubesInSpace

/-- 1. The loop squares at a place. -/
def loopSquaresAt (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (p : ℤ × ℤ × ℤ) : Set (Fin 3 × (ℤ × ℤ × ℤ)) :=
  {nc | f nc.1 nc.2 ≠ 0 ∧ corner3 p nc.1 nc.2}

/-- 2. The twelve squares a place is a corner of. -/
def cornerSq (p : ℤ × ℤ × ℤ) (nab : Fin 3 × Fin 2 × Fin 2) : Fin 3 × (ℤ × ℤ × ℤ) :=
  match nab.1.val with
  | 0 => (0, (p.1, p.2.1 - nab.2.1.val, p.2.2 - nab.2.2.val))
  | 1 => (1, (p.1 - nab.2.1.val, p.2.1, p.2.2 - nab.2.2.val))
  | _ => (2, (p.1 - nab.2.1.val, p.2.1 - nab.2.2.val, p.2.2))

/-- 3. A2's price at a place: a quarter for each loop square at it. -/
noncomputable def pricePerPlace (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (p : ℤ × ℤ × ℤ) : ℚ :=
  ((loopSquaresAt f p).ncard : ℚ) / 4

end APFOne.TubesInSpace
