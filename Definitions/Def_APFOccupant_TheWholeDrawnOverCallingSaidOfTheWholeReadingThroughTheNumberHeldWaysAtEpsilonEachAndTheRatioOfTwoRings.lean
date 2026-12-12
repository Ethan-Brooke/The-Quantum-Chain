/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheWholeDrawnOverCallingSaidOfTheWholeReadingThroughTheNumberHeldWaysAtEpsilonEachAndTheRatioOfTwoRings
title: The whole drawn over; calling said of the whole; a reading through the number; held ways at epsilon each;
 and the ratio of two rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:38 Pacific: "derive a", answering the tee-up of 08:45
 (TEE_UP_by_the_builder_the_scale_reading_for_S…): option (A), calling said of the whole, with epsilon written in.
 Before it, 08:36: "yes, leets do it... remember epsilon". Sib's MSG 405 states the requirement (the occupant
 reads numbers only up to a common scale) and the candidate. Drawn on: the calculus's first equation (a call made
 again is the call); the basement's sentence on oriented multiplicity, scoped away from the calculus
 (2026-12-09.1); call 8 (record 141, a whole read as the number of its ways); record 106 (each held way uses
 epsilon of its context's capacity; A2 realizes the cheapest tally).
status: SUPPLIED. Typing choices of this seat, named below. Nothing here is an input.
statement: definitions, on tallies of a context of n rings (row 528's types).
 1. drawnOver m t: the whole tally drawn m times over, each way's count times m.
 2. CallingOfTheWhole R: a reading R of the whole reads the whole drawn k times over, called once more, as before.
    This is the calculus's first equation said of the whole held form, not of a family's ways.
 3. ReadsThroughTheNumber R g: R is g of the tally's number (call 8's reading).
 4. heldWays t: the ways a tally holds, counted with multiplicity; by record 106 each uses epsilon of capacity.
 5. ratioOfTwo t: two rings' numbers read as their ratio in the complex numbers.
note: CallingOfTheWhole is said of the whole only. The basement's oriented multiplicity is said of a family's ways,
 not of the calculus; the two are kept on different objects here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace APFOccupant.ScaleReading

open APFOccupant.AnyRings

variable {n : ℕ}

/-- The whole drawn m times over. -/
def drawnOver (m : ℤ) (t : WayN n → ℤ) : WayN n → ℤ := fun v => m * t v

/-- Calling, said of the whole: the whole drawn k times over, called once more, is read as before. -/
def CallingOfTheWhole {β : Type*} (R : (WayN n → ℤ) → β) : Prop :=
  ∀ (t : WayN n → ℤ) (k : ℕ), 1 ≤ k → R (drawnOver ((k : ℤ) + 1) t) = R (drawnOver k t)

/-- Call 8's reading: the whole is read through its number. -/
def ReadsThroughTheNumber {β : Type*} (R : (WayN n → ℤ) → β) (g : (Fin n → GaussianInt) → β) : Prop :=
  ∀ t, R t = g (numN t)

/-- The held ways of a tally, counted with multiplicity: each uses epsilon of capacity (record 106). -/
def heldWays (t : WayN n → ℤ) : ℕ := ∑ v, (t v).natAbs

/-- Two rings' numbers read as a ratio. -/
noncomputable def ratioOfTwo (t : WayN 2 → ℤ) : ℂ := ((numN t 0 : GaussianInt) : ℂ) / ((numN t 1 : GaussianInt) : ℂ)

end APFOccupant.ScaleReading
