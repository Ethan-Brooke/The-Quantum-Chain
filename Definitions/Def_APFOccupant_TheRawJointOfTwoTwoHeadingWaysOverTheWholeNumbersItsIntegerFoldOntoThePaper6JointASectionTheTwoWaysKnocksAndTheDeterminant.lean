/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_TheRawJointOfTwoTwoHeadingWaysOverTheWholeNumbersItsIntegerFoldOntoThePaper6JointASectionTheTwoWaysKnocksAndTheDeterminant
title: The raw joint of two two-heading ways over the whole numbers (four of Sib's blocks, sixteen whole coordinates),
 its integer fold onto the Paper 6 joint, a section of the fold, each way's knock on the raw joint, and the
 determinant of a joint
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to the Auditor (Auditor 023): "Proceed with Sib and Builder. Resolve the factor of
 two and tie the joint pairing to the actual occupants, keeping the original admission and whole bill." The author to
 this seat, 2026-12-09 15:55 Pacific: "yes and yes" (record 144, and this seat's part of Auditor 023). Auditor 022 (the
 balanced coordinate map (a - d) + (b + c)i and the factor of two); Seeker 082 (fold82, raw82, section82, fourEntries82
 in Seeker.Joint082, rebuilt at this seat on the 079 rebuild). Imported: Sib's side passes 11 and 12 as carried in this
 pass; the Paper 6 joint of two ways (Def_APFPaper6_TwoWaysAtAPlace, 19 November).
status: SUPPLIED definition. Nothing here is an input.
statement: Raw4: one block of Sib's four whole coordinates (1x1, ix1, 1xi, ixi) for each pair of headings, the first
 way's heading first. raw4 a b: the raw product of two ways' numbers, block by block. fold: (a - d) + (b + c)i.
 fold4: the fold of each block, arranged as the Paper 6 joint. section4: each Gaussian number placed on the 1x1 and ix1
 coordinates, no division. knockFirst, knockSecond: the first way's knock on every block (times i on the left) and the
 second way's (times i on the right). agrees: every block a record on which the two knocks agree. jdet: the
 determinant of a joint, the first heading's entries times the second's crossed. ofTwo: Sib's two-ring number as a
 way's number. kA, kB: the operation that knocks heading 0 alone; tA, tB: the quarter turn of the headings; zA, zB:
 heading 0 knocked twice; each as what it makes of the two unit numbers (the Paper 6 opOn).
note: The determinant is the Seeker's minor81 (Seeker 081), said of the Paper 6 joint. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TwoOneRingOccupantsAtAJointTheirNumbersJoinedOverTheWholeNumbersEachOccupantsKnockAndTheOneIRecords
import Definitions.Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace APFOccupant.RankFour

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants

/-- The raw joint of two two-heading ways over the whole numbers: one of Sib's blocks for each pair of headings,
the first way's heading first. -/
@[ext] structure Raw4 where
  b00 : Joint
  b01 : Joint
  b10 : Joint
  b11 : Joint

/-- A way's number on its first heading, as a Gaussian number. -/
def top (x : Num4) : GaussianInt := ⟨x.r, x.x⟩

/-- A way's number on its second heading, as a Gaussian number. -/
def bottom (x : Num4) : GaussianInt := ⟨x.y, x.z⟩

/-- Two Gaussian numbers, one per heading, as a way's number. -/
def numOf (u v : GaussianInt) : Num4 := ⟨u.re, u.im, v.re, v.im⟩

/-- The raw product of two Gaussian numbers over the whole numbers, on Sib's four coordinates. -/
def rawOf (z w : GaussianInt) : Joint := ⟨z.re * w.re, z.im * w.re, z.re * w.im, z.im * w.im⟩

/-- The raw joint of two ways' numbers, block by block. -/
def raw4 (a b : Num4) : Raw4 :=
  ⟨rawOf (top a) (top b), rawOf (top a) (bottom b), rawOf (bottom a) (top b), rawOf (bottom a) (bottom b)⟩

/-- The integer fold of one block: (a - d) + (b + c)i. -/
def fold (x : Joint) : GaussianInt := ⟨x.a - x.d, x.b + x.c⟩

/-- The integer fold of the raw joint, arranged as the Paper 6 joint. -/
def fold4 (R : Raw4) : Joint2 := (numOf (fold R.b00) (fold R.b01), numOf (fold R.b10) (fold R.b11))

/-- A Gaussian number placed on the 1x1 and ix1 coordinates. -/
def sec (z : GaussianInt) : Joint := ⟨z.re, z.im, 0, 0⟩

/-- A section of the fold, entry by entry: no division. -/
def section4 (J : Joint2) : Raw4 := ⟨sec (top J.1), sec (bottom J.1), sec (top J.2), sec (bottom J.2)⟩

/-- The first way's knock on the raw joint: times i on the left, in every block. -/
def knockFirst (R : Raw4) : Raw4 := ⟨knockA R.b00, knockA R.b01, knockA R.b10, knockA R.b11⟩

/-- The second way's knock on the raw joint: times i on the right, in every block. -/
def knockSecond (R : Raw4) : Raw4 := ⟨knockB R.b00, knockB R.b01, knockB R.b10, knockB R.b11⟩

/-- A raw joint every block of which is a record on which the two knocks agree. -/
def agrees (R : Raw4) : Prop :=
  knockA R.b00 = knockB R.b00 ∧ knockA R.b01 = knockB R.b01 ∧ knockA R.b10 = knockB R.b10 ∧
    knockA R.b11 = knockB R.b11

/-- The determinant of a joint. -/
def jdet (J : Joint2) : GaussianInt := top J.1 * bottom J.2 - bottom J.1 * top J.2

/-- Sib's two-ring number as a way's number. -/
def ofTwo (x : APFOccupant.TwoRings.Two) : Num4 := numOf x.u x.v

/-- Knock heading 0 alone: the unit on heading 0 to i on heading 0. -/
def kA : Num4 := ⟨0, 1, 0, 0⟩

/-- Knock heading 0 alone: the unit on heading 1 stays. -/
def kB : Num4 := ⟨0, 0, 1, 0⟩

/-- The quarter turn of the headings: the unit on heading 0 to the unit on heading 1. -/
def tA : Num4 := ⟨0, 0, 1, 0⟩

/-- The quarter turn of the headings: the unit on heading 1 to minus the unit on heading 0. -/
def tB : Num4 := ⟨-1, 0, 0, 0⟩

/-- Heading 0 knocked twice: the unit on heading 0 to its minus. -/
def zA : Num4 := ⟨-1, 0, 0, 0⟩

/-- Heading 0 knocked twice: the unit on heading 1 stays. -/
def zB : Num4 := ⟨0, 0, 1, 0⟩

end APFOccupant.RankFour
