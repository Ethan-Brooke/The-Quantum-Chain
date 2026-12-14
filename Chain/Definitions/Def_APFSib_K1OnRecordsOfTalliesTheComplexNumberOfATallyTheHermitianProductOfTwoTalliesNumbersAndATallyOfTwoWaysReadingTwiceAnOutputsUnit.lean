/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1OnRecordsOfTalliesTheComplexNumberOfATallyTheHermitianProductOfTwoTalliesNumbersAndATallyOfTwoWaysReadingTwiceAnOutputsUnit
title: For K1 on records of tallies: a tally's number as complex numbers, the hermitian product of two tallies'
 numbers, and a tally of two ways whose number is twice an output's unit
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 07:47 ("yes"), to Sib's offer of 07:46: state on tallies alone that K1's
 table on records with the occupant's knock gives the hermitian product, without the raw form's matrices. Built on
 the master's context of n held rings, its tallies and their numbers (numN: one Gaussian number for each ring).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. tallyNum t: a tally's number, ring by ring, as complex numbers (Mathlib's map of the Gaussian integers into
    the complex numbers).
 2. tallyHerm t t': the hermitian product of two tallies' numbers, a Gaussian integer: over the rings, the first
    number's conjugate times the second.
 3. twoWays o: the tally of two ways on output o's ring: the way with both marks uncrossed, and for mark 3 the way
    with mark 7 crossed, for mark 7 the way with mark 3 crossed. Its number is twice the output's unit.
note: Nothing here is read on the raw form: a tally's number is the master's numN, and its hermitian product is
 Gaussian-integer arithmetic. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing

set_option autoImplicit false

namespace APFSib.K1OnRecordsOfTallies

open APFOccupant.AnyRings

variable {n : ℕ}

/-- 1. A tally's number, ring by ring, as complex numbers. -/
noncomputable def tallyNum (t : WayN n → ℤ) : Fin n → ℂ := fun k => GaussianInt.toComplex (numN t k)

/-- 2. The hermitian product of two tallies' numbers. -/
def tallyHerm (t t' : WayN n → ℤ) : GaussianInt := ∑ k, star (numN t k) * numN t' k

/-- 3. The tally of two ways on an output's ring whose number is twice the output's unit. -/
def twoWays (o : Fin n × Bool) : WayN n → ℤ := fun v =>
  if v.1 = o.1 ∧ (v.2 = (false, false) ∨ v.2 = (if o.2 then (true, false) else (false, true))) then 1 else 0

end APFSib.K1OnRecordsOfTallies
