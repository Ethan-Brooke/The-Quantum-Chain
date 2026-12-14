/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_OneRingAtEveryPointAFieldInStepWithOneRingTheRawUnitsOfAFieldOfMarksAndTheRawUnitsANumberHolds
title: One ring at every point: a field in step with one ring, the raw units of a field of marks, and the raw units a
 number holds
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 13:37: "B - but we need to rest of it figure out", choosing (b) of call 1 of
 the TEE_UP of 13:09 and 13:21 (the one world realizes "in step with one ring"; the master's in-steps stay, read as
 the same ratio drawn over by 1 + i; both in-steps alike). Call 2 (13:18): record 181's common scale reaches any
 common nonzero Gaussian factor. Used: the field of marks (APFOne.FieldOfMarks: MarkField, readAt, InStep); this
 packet's twenty-first file (unitsOfTwo, InStepOne) and nineteenth (scaleNum, onePlusI, unitOfWay). Basis line:
 built against master 9d389c6, BASIS 58; bears on record 107 and record 181; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (unitsAt) The raw units of a field of marks: at each point, the raw units of the two modulators' rings there.
 2. (InStepOneAt) A field of the grid's numbers in step with one ring with a field of marks: at every point, the
    field's number calibrated by 1 + i is what the marks there read as.
 3. (IsUnitG) A Gaussian unit: 1, i, −1 or −i, the raw unit of one held ring.
 4. (unitsHeld) The raw units a Gaussian number holds: the size of its real part and of its imaginary part, added.
 5. (rawUnits) The raw units a number of a place holds: those of its two headings, added.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_InStepWithOneRingTheRawJointRowCalibratedOnTheSecondWayIsTheOccupantsNumberAndTheFirstWaysOneRingAndTwoRings
import Definitions.Def_APFOne_AFieldOfMarksAContextOfTwoModulatorsAtEveryPointOfTheGridAndWhatItReadsThere

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneRing

open APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.InStep

/-- 1. The raw units of a field of marks, point by point. -/
def unitsAt (m : APFOne.FieldOfMarks.MarkField) : V3 → Num4 := fun p => unitsOfTwo (m p).1 (m p).2

/-- 2. A field in step with one ring: at every point, calibrated by 1 + i, it is what the marks there read as. -/
def InStepOneAt (F : V3 → Num4) (m : APFOne.FieldOfMarks.MarkField) : Prop :=
  ∀ p, scaleNum onePlusI (F p) = APFOne.FieldOfMarks.readAt m p

/-- 3. A Gaussian unit: 1, i, −1 or −i. -/
def IsUnitG (u : GaussianInt) : Prop := u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, -1⟩

/-- 4. The raw units a Gaussian number holds. -/
def unitsHeld (z : GaussianInt) : ℕ := z.re.natAbs + z.im.natAbs

/-- 5. The raw units a number of a place holds, on its two headings. -/
def rawUnits (q : Num4) : ℕ := q.r.natAbs + q.x.natAbs + q.y.natAbs + q.z.natAbs

end APFSib.MobiusOccupant.OneRing
