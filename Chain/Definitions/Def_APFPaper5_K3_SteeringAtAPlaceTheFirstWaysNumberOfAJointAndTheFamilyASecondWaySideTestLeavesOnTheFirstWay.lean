/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFPaper5_K3_SteeringAtAPlaceTheFirstWaysNumberOfAJointAndTheFamilyASecondWaySideTestLeavesOnTheFirstWay
title: Steering at a place: the first way's number of a joint of two ways, and the family that a side test of
 the second way leaves on the first way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12 (route 2, steps 2a to 2d), on the author's
 words of 13:04: "Type this up as the plan, send to sib and assign work then proceed". A direction; not a
 ruling. The joint of two ways at a place is APFPaper6.TwoWays.Joint2 as typed (Def_APFPaper6_TwoWaysAtAPlace):
 the second way's number where the first way is on each of its two headings. A number's two parts are two
 Gaussian integers, and a side of the second way is one part (MarkAndMaking.SideOpen: the first part for true,
 the second for false). The literature behind the reading: Stokes' four parameters of a beam; the
 Schrödinger and Hughston-Jozsa-Wootters account of the splits of one mixture; Gisin's no-signalling argument
 (the builder's REVIEW of 10:52).
status: SUPPLIED definitions, each a typing choice of this seat and none ruled.
statement: definitions only, and no claim.
 1. stokes a1 a2 b1 b2: the four-part number of a first-way pair (a, b) of Gaussian integers, a = a1 + i a2,
    b = b1 + i b2: its total |a|^2 + |b|^2, its difference |a|^2 - |b|^2, and twice the real and imaginary parts
    of a times the conjugate of b. Stokes' parameters of the pair.
 2. memberOn s J: the number of what the first way holds where the second way is found on side s: the first
    way's pair read from side s's part of each of the joint's two numbers.
 3. famFirst J: the family the second way's side test leaves on the first way: the two members' numbers.
 4. numFirst J: the first way's number of the joint: the sum of the two members' numbers.
 5. OrthoCols k A B: the second-way operation APFPaper6.TwoWays.opOn A B has orthogonal columns, each of
    weight k: the conjugate transpose times the operation is k times the unit.
 6. sumDiff J: the second-way operation that sends its two parts to their sum and difference, done on J.
 7. nmul k q: a number times a whole number. sumN: the sum of a list of numbers.
note: Beside the chain, not under it. The family of item 3 is the first way's members told apart by the second
 way's side, with no record of that side on the first way. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace APFPaper5.K3.Steering

open APFPaper6.TurnRule3

/-- Stokes' four-part number of a first-way pair of Gaussian integers `a1 + i a2` and `b1 + i b2`. -/
def stokes (a1 a2 b1 b2 : ℤ) : Num4 :=
  ⟨a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2, a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2,
    2 * (a1 * b1 + a2 * b2), 2 * (a2 * b1 - a1 * b2)⟩

/-- The number of what the first way holds where the second way is found on side `s`. -/
def memberOn : Bool → APFPaper6.TwoWays.Joint2 → Num4
  | true, J => stokes J.1.r J.1.x J.2.r J.2.x
  | false, J => stokes J.1.y J.1.z J.2.y J.2.z

/-- The family the second way's side test leaves on the first way: its two members' numbers. -/
def famFirst (J : APFPaper6.TwoWays.Joint2) : List Num4 := [memberOn true J, memberOn false J]

/-- The first way's number of a joint: the sum of the two members' numbers. -/
def numFirst (J : APFPaper6.TwoWays.Joint2) : Num4 := nadd (memberOn true J) (memberOn false J)

/-- The second-way operation `opOn A B` has orthogonal columns, each of weight `k`. -/
def OrthoCols (k : ℤ) (A B : Num4) : Prop :=
  weight A = k ∧ weight B = k ∧ A.r * B.r + A.x * B.x + A.y * B.y + A.z * B.z = 0 ∧
    A.x * B.r - A.r * B.x + A.z * B.y - A.y * B.z = 0

/-- The second-way operation that sends its two parts to their sum and difference, done on a joint. -/
def sumDiff (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  APFPaper6.TwoWays.actSecond ⟨1, 0, 1, 0⟩ ⟨1, 0, -1, 0⟩ J

/-- A number times a whole number. -/
def nmul (k : ℤ) (q : Num4) : Num4 := ⟨k * q.r, k * q.x, k * q.y, k * q.z⟩

/-- The sum of a list of numbers. -/
def sumN : List Num4 → Num4
  | [] => ⟨0, 0, 0, 0⟩
  | q :: l => nadd q (sumN l)

end APFPaper5.K3.Steering
