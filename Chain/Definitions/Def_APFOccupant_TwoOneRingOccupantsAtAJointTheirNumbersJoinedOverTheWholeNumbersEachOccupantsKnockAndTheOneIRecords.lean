/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 11, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 16:02; not gated, not reviewed)
name: APFOccupant_TwoOneRingOccupantsAtAJointTheirNumbersJoinedOverTheWholeNumbersEachOccupantsKnockAndTheOneIRecords
title: Two one-ring occupants at a joint, their numbers joined over the whole numbers: four whole coordinates, each
 occupant's knock, minus, and the one-i records
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 11 (package sha256 17e5413eeaac643615b10e16cb1b589d0a6a2eba297545b50ebdc81a01494f66;
 theorem file sha256 253da79803f18de0eb3e772c65b75a7012615f9926e9d1f200f32c0f7d615038): her definitions, moved here unchanged so that the master's theorem
 file holds no definition. Carried on the author to this seat, 2026-12-09 15:55 Pacific: "yes and yes" (record 144, and this seat's part of Auditor 023,
 the four-component joint test, for which Sib asks these files carried: MSG sib 286 section 3).
status: SUPPLIED definition. Nothing here is an input.
statement: Joint: four whole coordinates, on 1x1, ix1, 1xi and ixi. knockA is times i on the left; knockB times i on
 the right; neg is minus; oneI z is the record (re z, im z, im z, -re z).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFOccupant.TwoOccupants

/-- The joint of two one-ring occupants' numbers, over the whole numbers: coordinates on 1x1, ix1, 1xi, ixi. -/
@[ext] structure Joint where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- A's knock: times i on the left. -/
def knockA (x : Joint) : Joint := ⟨-x.b, x.a, -x.d, x.c⟩

/-- B's knock: times i on the right. -/
def knockB (x : Joint) : Joint := ⟨-x.c, -x.d, x.a, x.b⟩

def neg (x : Joint) : Joint := ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- The one-i records, read as a Gaussian number. -/
def oneI (z : GaussianInt) : Joint := ⟨z.re, z.im, z.im, -z.re⟩

end APFOccupant.TwoOccupants
