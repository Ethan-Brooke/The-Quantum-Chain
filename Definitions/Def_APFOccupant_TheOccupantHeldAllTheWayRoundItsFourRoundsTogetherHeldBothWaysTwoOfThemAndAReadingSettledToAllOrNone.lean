/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheOccupantHeldAllTheWayRoundItsFourRoundsTogetherHeldBothWaysTwoOfThemAndAReadingSettledToAllOrNone
title: The occupant held all the way round, its four rounds together; held both ways, two of them; and a reading
 settled to all or none
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 09:52 Pacific: "yes, thats better", to this seat's
 proposal of 09:50: change S3 from "held both ways round at once" to "held all the way round at once", all four
 rounds of the occupant's circuit, and test it with the sheared tiling as the control. Drawn on: pass 605 (the
 strip's round, its round back, and both ways held together); pass 607 (AT49, a hold beside a record changes nothing
 recorded); R 179 (a hold keeps no record in any party); pass 609 (the round about a square, rotSq; twice round; the sheared tiling); pass 610.
status: SUPPLIED. Typing choices of this seat, named below. Nothing here is an input. S3 as changed is the
 author's word of 09:52 to type it as a test; it is not ruled into the form.
statement: definitions only, and no claim.
 1. allRound x: the occupant held all the way round, its four rounds side by side (S3 as changed). Said of
    the occupant's whole held form, one round common to all its rings, never ring by ring (Sib's MSG 410, §3).
 2. mark S s: whether the square s is turned, read as one or nought.
 3. heldAllRound S s0 s: the square s read at all four rounds about the square s0, the occupant's loop.
 4. heldBothWays S s0 s: s read at the round and the round back about s0 (S3 as it stood).
 5. SettledAllRound, SettledBothWays: every such reading is settled to all or none.
note: Why a held reading is all or none: a reading of the world that took one value at two rounds and another
 at the other two would tell the rounds apart, so the world would keep a record of where the hold stands. R 179
 (a hold keeps no record in any party), read with the world as a party, and AT49 rule that out (Sib's MSG 410,
 §4). That reading is not ruled. Held all round, the occupant is blind to its own hand: S3 gives no hand.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Definitions.Def_APFOccupant_TheRoundAboutOneTurnedSquareTwiceRoundTheShearedTilingAndOnePeriodOfSideFourWithTheTubeSquaresAndTheShearedSquares

set_option autoImplicit false

namespace APFOccupant.AllRound

open APFOccupant.StripForm APFOne.TilingUnderH

/-- 1. The occupant held all the way round: its four rounds side by side. -/
def allRound {R : Type*} [AddCommGroup R] (x : R × R) : R × R :=
  x + round x + round (round x) + round (round (round x))

open Classical in
/-- 2. Whether the square `s` is turned, read as one or nought. -/
noncomputable def mark (S : Set (ℤ × ℤ)) (s : ℤ × ℤ) : ℕ := if s ∈ S then 1 else 0

/-- 3. The square `s` read at all four rounds about the square `s0`. -/
noncomputable def heldAllRound (S : Set (ℤ × ℤ)) (s0 s : ℤ × ℤ) : ℕ :=
  mark S s + mark S (rotSq s0 s) + mark S (rotSq s0 (rotSq s0 s)) +
    mark S (rotSq s0 (rotSq s0 (rotSq s0 s)))

/-- 4. The square `s` read at the round and the round back about `s0`. -/
noncomputable def heldBothWays (S : Set (ℤ × ℤ)) (s0 s : ℤ × ℤ) : ℕ :=
  mark S (rotSq s0 s) + mark S (rotSq s0 (rotSq s0 (rotSq s0 s)))

/-- 5. Every reading held all round, or held both ways, is settled to all or none. -/
def SettledAllRound (S : Set (ℤ × ℤ)) (s0 : ℤ × ℤ) : Prop :=
  ∀ s, heldAllRound S s0 s = 0 ∨ heldAllRound S s0 s = 4

def SettledBothWays (S : Set (ℤ × ℤ)) (s0 : ℤ × ℤ) : Prop :=
  ∀ s, heldBothWays S s0 s = 0 ∨ heldBothWays S s0 s = 2

end APFOccupant.AllRound
