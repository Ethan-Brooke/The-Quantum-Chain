/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPaper5_K2_UnderRecord145AHoldIsTheKnocksMomentsSuperposedOnAPlacesTwoOutputsTheClocksTwoMomentsTheirCarryAndNumber
title: Under record 145, a hold is the knock's moments superposed on a place's two outputs; the clock's two moments,
 added and opposed; a drawing carried by a step; and a drawing's number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 16:23 Pacific: "as hold is an alignment of
 superposition? so trhere is no record to keep..."; 16:31 Pacific: "yes" (record 145: "A hold is the occupant's
 moments of re-entry superposed", ruled as a reading of record 122, part 2). Record 122, part 2 (basement since
 2026-12-08.1): a hold is the occupant's own step of re-entry; that step is the knock on a place's two outputs (row
 454, knock in APFPaper5.K2.RunOfKnocks). The basement's side-by-side sentence, typed in row 517 (APFOriented: a
 drawing, once, omult). Sib's side pass 10 (MSG sib 283: the clock's two moments superposed are held by rest and read
 nothing), whose idea this follows on the two outputs.
status: A RULING TYPED. Record 145, read as above.
statement: rev crosses both outputs. moments x: the knock's four moments from x, drawn once each side by side.
 restMoments x: the clock's two moments (rest is the knock done twice), x and its rest, drawn side by side.
 opposedRest x: x drawn and its rest drawn opposed. carry f c: the drawing c with each mark moved where the step f
 takes it. IsHold c (record 145): c is the knock's moments superposed, or the clock's two moments superposed, from
 some way. numOf c: the drawing's number, each way's Gaussian number of its two output signs (the unit ways on a
 heading) times how often it is drawn, added.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFPaper5.K2.Record145

open APFPaper5.K2.RunOfKnocks APFOriented

/-- The reverse of a way on a place's two outputs: both outputs crossed. -/
def rev (x : Bool × Bool) : Bool × Bool := (!x.1, !x.2)

/-- Record 145: the knock's moments from `x`, drawn once each side by side. -/
def moments (x : Bool × Bool) : Drawing (Bool × Bool) :=
  once x + once (knock x) + once (knock (knock x)) + once (knock (knock (knock x)))

/-- Record 145, for the clock (rest is the knock done twice): its two moments from `x`, drawn side by side. -/
def restMoments (x : Bool × Bool) : Drawing (Bool × Bool) := once x + once (knock (knock x))

/-- The clock's two moments from `x`, drawn opposed. -/
def opposedRest (x : Bool × Bool) : Drawing (Bool × Bool) := once x - once (knock (knock x))

/-- A drawing carried by a step: each mark moved where the step takes it. -/
def carry (f : Bool × Bool → Bool × Bool) (c : Drawing (Bool × Bool)) : Drawing (Bool × Bool) :=
  fun y => ∑ x, if f x = y then c x else 0

/-- Record 145: a hold is the occupant's moments of re-entry superposed. -/
def IsHold (c : Drawing (Bool × Bool)) : Prop := ∃ x, c = moments x ∨ c = restMoments x

/-- A drawing's number: each way's Gaussian number of its two output signs, times how often it is drawn, added. -/
def numOf (c : Drawing (Bool × Bool)) : GaussianInt :=
  ∑ x, (c x : GaussianInt) * ⟨APFMark.Inside.signZ x.1, APFMark.Inside.signZ x.2⟩

end APFPaper5.K2.Record145
