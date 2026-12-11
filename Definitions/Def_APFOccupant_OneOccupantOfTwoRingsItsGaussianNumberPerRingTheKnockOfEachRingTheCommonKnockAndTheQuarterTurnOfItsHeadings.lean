/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 12, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 16:02; not gated, not reviewed)
name: APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings
title: One occupant of two rings: one Gaussian number per ring, the knock of ring 0 alone and of ring 1 alone, the common
 knock, and the quarter turn of its two headings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 12 (package sha256 f5138df34964aa0abf5eb1639d2799784d55aa2c8ed44dd4925481e52e972c7d;
 theorem file sha256 8197cfcaa1683dc55c29d38451f1a318b37815ad0d5711975425a6ae0c6ebf4a): her definitions, moved here unchanged so that the master's theorem
 file holds no definition. Carried on the author to this seat, 2026-12-09 15:55 Pacific: "yes and yes" (record 144, and this seat's part of Auditor 023,
 the four-component joint test, for which Sib asks these files carried: MSG sib 286 section 3).
status: SUPPLIED definition. Nothing here is an input.
statement: Two: one Gaussian number per ring (call 8, record 141). knock0 and knock1 knock one ring alone (record 144,
 "re-enter one ring alone"); knockAll knocks every ring (row 528, statement 9); turnHeadings turns the two headings a
 quarter, (u, v) to (-v, u) (record 144, "turn its own headings"); negT is minus on both.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFOccupant.TwoRings

/-- One occupant of two rings: one Gaussian number per ring. -/
@[ext] structure Two where
  u : GaussianInt
  v : GaussianInt

def iG : GaussianInt := ⟨0, 1⟩

/-- Knock ring 0 alone. -/
def knock0 (x : Two) : Two := ⟨iG * x.u, x.v⟩
/-- Knock ring 1 alone. -/
def knock1 (x : Two) : Two := ⟨x.u, iG * x.v⟩
/-- The common knock: every ring knocked. -/
def knockAll (x : Two) : Two := ⟨iG * x.u, iG * x.v⟩
/-- A quarter turn of the two headings: heading 0 to heading 1, heading 1 to heading 0 reversed. -/
def turnHeadings (x : Two) : Two := ⟨-x.v, x.u⟩
def negT (x : Two) : Two := ⟨-x.u, -x.v⟩

end APFOccupant.TwoRings
