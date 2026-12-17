/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore
title: The joint of two occupants as record 152 counts it, pair by pair; each member's knock; the product and
 conjugate readings; and the score
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:00 Pacific: "close it", of the carrier identification (Sib's review of 18:58,
 route 1: build the two-occupant joint as records 152 and 155 count it and test which sheet its readings see). The
 ruling of 20 November 00:55 HST ("Yes"; "But we should derive it"): two things at a place hold pairs and sums of
 pairs, with one quarter turn shared, and nothing more. Records 152 and 155: composites at K4 are read by record 152's
 joint reading, joint ways pairing a way of one with a way of the other, counted by the pair. Auditor 194A and 196:
 the shared turn is charged once at pairOf, as the identification of the physical carrier with that pairing.
status: SUPPLIED definitions. The typing choice: record 152's joint ways, counted pair by pair over the whole numbers,
 are the joint's whole coefficients on the four products 1·1, 1·i, i·1, i·i of the two members' parts; nothing is
 identified beyond what the pairs and their sums give.
statement: in words. JointM: the joint, four whole coefficients. pairM z w: the pair of the first member's number z
 and the second's w. knockFirst, knockSecond: one member's number turned a quarter (1 to i, i to -1), in its own
 place. productReading: the joint read through the Gaussian product of the pair. conjReading: read through the first
 number times the second's conjugate. scoreJM: the score pair by pair, each member's overlap multiplied, summed over
 the pairs.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace APFSib.JointSheets

open Matrix

/-- The joint of two occupants' numbers as record 152 counts it, pair by pair: its whole coefficients on the four
products `1·1`, `1·i`, `i·1`, `i·i` of the two members' parts. -/
abbrev JointM : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- A pair: the first occupant's number `z` with the second's `w`. -/
def pairM (z w : GaussianInt) : JointM := !![z.re * w.re, z.re * w.im; z.im * w.re, z.im * w.im]

/-- The first member knocked: its number turned a quarter (`1 ↦ i`, `i ↦ -1` in the first place). -/
def knockFirst (C : JointM) : JointM := !![-C 1 0, -C 1 1; C 0 0, C 0 1]

/-- The second member knocked: its number turned a quarter (`1 ↦ i`, `i ↦ -1` in the second place). -/
def knockSecond (C : JointM) : JointM := !![-C 0 1, C 0 0; -C 1 1, C 1 0]

/-- The joint read through the Gaussian product of the pair. -/
def productReading (C : JointM) : GaussianInt := ⟨C 0 0 - C 1 1, C 0 1 + C 1 0⟩

/-- The joint read through the conjugate product of the pair: the first member's number times the second's
conjugate. -/
def conjReading (C : JointM) : GaussianInt := ⟨C 0 0 + C 1 1, C 1 0 - C 0 1⟩

/-- The score pair by pair: each member's overlap, multiplied, summed over the pairs. -/
def scoreJM (C C' : JointM) : ℤ := ∑ a, ∑ b, C a b * C' a b

end APFSib.JointSheets
