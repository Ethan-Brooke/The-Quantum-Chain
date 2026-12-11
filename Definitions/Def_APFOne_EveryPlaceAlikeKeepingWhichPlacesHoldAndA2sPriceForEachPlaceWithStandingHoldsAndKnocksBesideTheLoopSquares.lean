/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_EveryPlaceAlikeKeepingWhichPlacesHoldAndA2sPriceForEachPlaceWithStandingHoldsAndKnocksBesideTheLoopSquares
title: Every place alike, keeping which places hold as well as the counts; and A2's price for each place, with standing holds and the occupant's knocks beside the loop squares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 17:32 Pacific: "53 (a). 50 yes. 52 yes once 504 is
 typed" (record 138), on the TEE_UP of call 53 of 17:26. Call 53 (a): the occupant's knock at one place keeps a
 record. Its named readings: record 135 (b) keeps which places hold; A2's price is compared for each place. The
 rulings of 21 November 05:07 (which places hold is a record that is kept), 05:37 (running the rule with the turn
 at the places that hold keeps no record; by pass 147, changing which places hold keeps a record) and 06:10.
 Records 114, 122 and 135 (c). Row 502: the loop squares at a place and A2's price for each place.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. H3h f holds: every place alike, keeping which places hold: for any two places, some turn and move of the grid
    keeps every count with its sign, keeps which places hold, and takes the one place to the other.
 2. priceAll f holds kn p: A2's price at the place p: a quarter for each loop square at p (row 502), one for a
    standing hold at p (21 November 05:07), and one for each knock of the occupant that p's reading of its unit
    uses (call 53 (a): such a knock is charged at least the floor, at every reading).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheLoopSquaresAtAPlaceTheTwelveSquaresAPlaceIsACornerOfAndAsPriceForEachPlaceOneRecordForEachLoopSquareSharedAmongItsFourCorners
import Mathlib.Algebra.Group.Indicator

set_option autoImplicit false

namespace APFOne.TubesInSpace

/-- 1. Every place alike, keeping which places hold. -/
def H3h (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (holds : Set (ℤ × ℤ × ℤ)) : Prop :=
  ∀ p q : ℤ × ℤ × ℤ, ∃ r t, keeps3 f r t ∧ (∀ x, x ∈ holds ↔ act r t x ∈ holds) ∧ act r t p = q

/-- 2. A2's price at a place, with standing holds and the occupant's knocks. -/
noncomputable def priceAll (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4) (holds : Set (ℤ × ℤ × ℤ))
    (kn : ℤ × ℤ × ℤ → ℕ) (p : ℤ × ℤ × ℤ) : ℚ :=
  pricePerPlace f p + holds.indicator (fun _ => (1 : ℚ)) p + (kn p : ℚ)

end APFOne.TubesInSpace
