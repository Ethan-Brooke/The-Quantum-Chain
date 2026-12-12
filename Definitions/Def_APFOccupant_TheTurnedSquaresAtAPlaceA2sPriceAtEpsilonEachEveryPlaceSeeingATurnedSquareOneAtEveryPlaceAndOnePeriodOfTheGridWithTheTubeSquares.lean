/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheTurnedSquaresAtAPlaceA2sPriceAtEpsilonEachEveryPlaceSeeingATurnedSquareOneAtEveryPlaceAndOnePeriodOfTheGridWithTheTubeSquares
title: The turned squares at a place; A2's price, epsilon for each turned square; every place seeing a turned
 square; one at every place; and one period of the grid, side two, with the tube form's squares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:57 Pacific: "yes", to this seat's question of 08:56:
 try to derive "exactly one per place" (S4) from the least-price argument, and take in the Seeker's 139 files for
 intake checks. The Seeker's MSG 139 found that S1 to S3 do not select the squares, and named row 502's visibility
 and least-price hypotheses as the route to S4, to be derived separately. Drawn on: record 135 (c) (A2's price,
 one record for each loop square); B06 (epsilon a record); record 106 (A2 realizes the cheapest); row 501 (a place
 sees its unit where an odd count of turned squares meets it); row 502 (the same least price, there under every
 place alike); the author's "remember epsilon" (08:36).
status: SUPPLIED. Typing choices of this seat, named below. Nothing here is an input.
statement: definitions, on any finite world of places and squares with a set of corners for each square.
 1. countAt corners T p: the turned squares (those in T) that have p as a corner.
 2. price eps T: A2's price, epsilon for each turned square (one record each, record 135 (c)).
 3. EveryPlaceSees: every place lies on at least one turned square. Row 501's "an odd count" implies it.
 4. OneAtEveryPlace: K, every place lies on exactly one turned square.
 5. Place2, corners2: one period of the grid, side two in each axis, its squares named by normal and lower corner.
 6. tubeSquares2: the tube form's turned squares in that period. everyThirdAxisSquare2: every square with
    normal along the third axis turned, a visible pattern that is not K.
note: A finite world is one period of a periodic pattern, or a torus. The price of a whole infinite grid is not a
 number; comparing prices per period is this seat's reading of A2 on the grid.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.LeastPrice

variable {P Q : Type*} [Fintype P] [DecidableEq P]

/-- The turned squares a place is a corner of. -/
def countAt (corners : Q → Finset P) (T : Finset Q) (p : P) : ℕ := (T.filter (fun q => p ∈ corners q)).card

/-- A2's price: epsilon for each turned square, one record each. -/
def price (ε : ℕ) (T : Finset Q) : ℕ := ε * T.card

/-- Every place lies on a turned square. -/
def EveryPlaceSees (corners : Q → Finset P) (T : Finset Q) : Prop := ∀ p, 1 ≤ countAt corners T p

/-- K: every place lies on exactly one turned square. -/
def OneAtEveryPlace (corners : Q → Finset P) (T : Finset Q) : Prop := ∀ p, countAt corners T p = 1

/-- One period of the grid, side two: places. -/
abbrev Place2 : Type := ZMod 2 × ZMod 2 × ZMod 2

/-- The corners of the square with normal `n` and lower corner `c`. -/
def corners2 : Fin 3 × Place2 → Finset Place2
  | (n, (x, y, z)) =>
    if n = 0 then {(x, y, z), (x, y + 1, z), (x, y, z + 1), (x, y + 1, z + 1)}
    else if n = 1 then {(x, y, z), (x + 1, y, z), (x, y, z + 1), (x + 1, y, z + 1)}
    else {(x, y, z), (x + 1, y, z), (x, y + 1, z), (x + 1, y + 1, z)}

/-- The tube form's turned squares in one period: normal along the third axis, lower corner at even places. -/
def tubeSquares2 : Finset (Fin 3 × Place2) := {(2, (0, 0, 0)), (2, (0, 0, 1))}

/-- Every square with normal along the third axis turned. -/
def everyThirdAxisSquare2 : Finset (Fin 3 × Place2) := Finset.univ.filter (fun q => q.1 = 2)


end APFOccupant.LeastPrice
