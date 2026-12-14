/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_TwoIAJointScaledEntryByEntryTheJointFieldAndTheOneWorldsStateCalibratedAndAJointWithEveryPartEven
title: Two i; a joint scaled entry by entry; the joint field and the one world's state calibrated; and a joint with
 every part even
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 10:05: "Keep going", after the nineteenth packet (MSG sib 452): the joint field
 over pairs of places, where the one world's "in step" is said. Used: the joint of two ways (APFPaper6.TwoWays.Joint2),
 the joint field (APFPaper6.TwoWaysGrid.JField), the one world (APFOne.St); this packet's nineteenth file (scaleNum).
 Basis line: built against master c526a19, BASIS 58; bears on record 107 and call 8; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (twoI) The Gaussian number 2i, which is (1 + i) twice.
 2. (jscale) A joint of two ways with each of its four Gaussian entries multiplied by c.
 3. (jcalib) A joint field with every joint multiplied by 2i, entry by entry.
 4. (calibOne) A state of the one world with its grid's joint field calibrated, its records and marks as they were.
 5. (EvenParts, JEven) A number, or a joint, with every part even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnePlusIAPlacesNumberScaledRingByRingTheGridFieldCalibratedAndTheRawUnitOfEachWayOfAHeldRing
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

namespace APFSib.MobiusOccupant.JointCalibration

open APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration

/-- 1. The Gaussian number 2i. -/
def twoI : GaussianInt := ⟨0, 2⟩

/-- 2. A joint with each of its four Gaussian entries multiplied by `c`. -/
def jscale (c : GaussianInt) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (scaleNum c J.1, scaleNum c J.2)

/-- 3. A joint field with every joint multiplied by 2i, entry by entry. -/
def jcalib (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField := fun p q => jscale twoI (Ψ p q)

/-- 4. A state of the one world with its grid's joint field calibrated. -/
def calibOne {g : APFOne.Ctx} (x : APFOne.St g) : APFOne.St g := ((x.1.1, jcalib x.1.2), x.2)

/-- 5. A number with every part even. -/
def EvenParts (q : Num4) : Prop := q.r % 2 = 0 ∧ q.x % 2 = 0 ∧ q.y % 2 = 0 ∧ q.z % 2 = 0

/-- 5. A joint with every part even. -/
def JEven (J : APFPaper6.TwoWays.Joint2) : Prop := EvenParts J.1 ∧ EvenParts J.2

end APFSib.MobiusOccupant.JointCalibration
