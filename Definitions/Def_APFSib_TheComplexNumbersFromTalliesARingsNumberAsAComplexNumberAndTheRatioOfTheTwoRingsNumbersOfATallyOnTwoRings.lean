/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheComplexNumbersFromTalliesARingsNumberAsAComplexNumberAndTheRatioOfTheTwoRingsNumbersOfATallyOnTwoRings
title: For the complex numbers from tallies: a ring's number as a complex number, and the ratio of the two rings'
 numbers of a tally on two rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 08:09: "lets keep pushing here and derive the rest of this - lets get to
 complex numbers from the inputs". Built on the master's context of n held rings, its tallies and their numbers
 (numN), whose Gaussian form is a theorem of oriented multiplicity and the knock (Closet bd23d78).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. numC t k: ring k's number of the tally t, as a complex number (Mathlib's map of the Gaussian integers into the
    complex numbers).
 2. ratio t: for a tally on two rings, ring 1's number over ring 0's.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing

set_option autoImplicit false

namespace APFSib.ComplexFromTallies

open APFOccupant.AnyRings

/-- 1. A ring's number of a tally, as a complex number. -/
noncomputable def numC {n : ℕ} (t : WayN n → ℤ) (k : Fin n) : ℂ := GaussianInt.toComplex (numN t k)

/-- 2. For a tally on two rings, ring 1's number over ring 0's. -/
noncomputable def ratio (t : WayN 2 → ℤ) : ℂ := numC t 1 / numC t 0

end APFSib.ComplexFromTallies
