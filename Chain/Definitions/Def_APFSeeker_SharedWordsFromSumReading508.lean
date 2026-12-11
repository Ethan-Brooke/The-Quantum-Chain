/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromSumReading508
title: The Seeker's shared words from his side-tree file SumReading508, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file SumReading508.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions APFOccupant.Sum508.JtSum, APFOccupant.Sum508.UpToUnit, APFOccupant.Sum508.Vec.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt


set_option autoImplicit false

namespace APFOccupant.Sum508

/-- A member's number: one Gaussian number per ring, the shape of row 569's contexts. -/
abbrev Vec (n : ℕ) := Fin n → GaussianInt
/-- Equal up to a common phase: one unit carries the one to the other. -/
abbrev UpToUnit (n : ℕ) : Setoid (Vec n) := MulAction.orbitRel GaussianIntˣ (Vec n)
/-- The sum reading of a family, compared up to a common phase. -/
def JtSum {n : ℕ} (fam : List (Vec n)) : Quotient (UpToUnit n) :=
  Quotient.mk (UpToUnit n) fam.sum
end APFOccupant.Sum508

