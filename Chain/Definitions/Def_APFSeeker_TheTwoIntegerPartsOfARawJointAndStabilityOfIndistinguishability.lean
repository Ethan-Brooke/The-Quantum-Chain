/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_TheTwoIntegerPartsOfARawJointAndStabilityOfIndistinguishability
title: The two integer planes, equality under turns and what an additive reader retains
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The two integer planes, equality under turns and what an additive reader retains. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace Seeker.Loss318

open APFSib.JointSheets Matrix

def plane (d : Bool) (a b : ℤ) : JointM :=
  if d then !![a,b;b,-a] else !![a,-b;b,a]

def part (d : Bool) (X : JointM) : JointM :=
  if d then X - knockFirst (knockSecond X) else X + knockFirst (knockSecond X)

def number (d : Bool) (X : JointM) : GaussianInt :=
  if d then productReading X else conjReading X

def stable {V : Type*} [AddCommGroup V] (R : JointM →+ V) : Prop :=
  ∀ X, R X = 0 → R (knockFirst X) = 0 ∧ R (knockSecond X) = 0

def exactOn {V : Type*} [AddCommGroup V] (R : JointM →+ V) (d : Bool) : Prop :=
  ∀ X Y, R X = R Y ↔ number d X = number d Y

end Seeker.Loss318
