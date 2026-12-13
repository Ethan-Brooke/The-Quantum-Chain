/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_InStepWithOneRingTheRawJointRowCalibratedOnTheSecondWayIsTheOccupantsNumberAndTheFirstWaysOneRingAndTwoRings
title: In step with one ring: the raw joint row, calibrated on the second way, is the occupant's number; and the first
 way's one ring and two rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 12:51: "Proceed", on settling the scale of the one world's "in step"
 (MSG sib 453: it sets a raw joint row equal to the number of one context, which is at scale 1 + i). Used: the one
 world (APFOne.St, APFOne.Agree); the two modulators' reading (APFMark.Inside.numOfTwo, firstOf, secondOf); this
 packet's nineteenth file (scaleNum, onePlusI). Basis line: built against master ea5791c, BASIS 58; bears on record
 107; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (InStepOne) In step with one ring, at a pair of places: the first way's row of the raw joint there, calibrated
    by 1 + i, is what the two modulators read as.
 2. (oneRingFF) A place's number for the first way holding one held ring, in the way with marks 3 and 7 both
    unturned, on its first heading.
 3. (twoRingsFFTF) A place's number for the first way holding two held rings on its first heading, one with marks 3
    and 7 both unturned and one with mark 3 turned.
 4. (unitsOfTwo) The raw units of the two modulators' rings, as a number of a place: on each heading, the raw unit of
    the way of one modulator's ring (marks 3 and 7), one held ring each.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoIAJointScaledEntryByEntryTheJointFieldAndTheOneWorldsStateCalibratedAndAJointWithEveryPartEven
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld

set_option autoImplicit false

namespace APFSib.MobiusOccupant.InStep

open APFPaper6.TurnRule3 APFSib.MobiusOccupant.Calibration

/-- 1. In step with one ring, at a pair of places. -/
def InStepOne (a : APFOne.GCtx) (p0 q0 : V3) (x : APFOne.St (a, APFMark.Inside.twoModulators)) : Prop :=
  scaleNum onePlusI (x.1.2 p0 q0).1 =
    APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)

/-- 2. The first way holding one held ring, both marks unturned, on its first heading. -/
def oneRingFF : Num4 := ⟨1, 1, 0, 0⟩

/-- 3. The first way holding two held rings on its first heading: both marks unturned, and mark 3 turned. -/
def twoRingsFFTF : Num4 := ⟨0, 2, 0, 0⟩

/-- 4. The raw units of the two modulators' rings, one held ring on each heading. -/
def unitsOfTwo (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) : Num4 :=
  ⟨(unitOfWay ((APFMark.Inside.readsCell z1).2 3) ((APFMark.Inside.readsCell z1).2 7)).re,
    (unitOfWay ((APFMark.Inside.readsCell z1).2 3) ((APFMark.Inside.readsCell z1).2 7)).im,
    (unitOfWay ((APFMark.Inside.readsCell z2).2 3) ((APFMark.Inside.readsCell z2).2 7)).re,
    (unitOfWay ((APFMark.Inside.readsCell z2).2 3) ((APFMark.Inside.readsCell z2).2 7)).im⟩

end APFSib.MobiusOccupant.InStep
