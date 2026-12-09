/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
title: Sib's 13:28 route, its definitions in tree form: a way's number read as two complex numbers, its part with the
 axis and its part against it; two numbers added part by part; a number's reverse; the complex determinant of two
 pairs; and a pair times a complex number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:21 Pacific: "pursue the lead, and check on sibs,
 velocity, and motion items. Make sure those are attached to the spine also." A direction; not a ruling. Sib's MSG 233
 (07:28) and her check file Derive1328/CarryingGoesWithTheKnock.lean (99cb5624…767f, in her package
 sib_13_28_derived_up_to_the_hand_check_2026-12-08.zip, 5777d7f9…7a4e), built at this seat with her results. Her five
 definitions are carried here word for word, in this seat's namespace, so that the theorem file beside this one holds
 none.
status: SUPPLIED definitions, Sib's typing choices, none ruled. The reading toC is the two-part reading of a place's
 number (cpart, the one-link file), which rests on 19 Nov 13:31's first half.
statement: definitions only, and no claim: toC, add4, neg4, det2, cm.
note: Beside the chain, not under it. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Mathlib.Data.Complex.Basic

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links
open Complex (I)

namespace APFOne.SibsCarryingByComplexMultiples

/-- A way's number read as two complex numbers, its part with the axis and its part against it. -/
noncomputable def toC (q : Num4) : ℂ × ℂ := ((q.r : ℂ) + (q.x : ℂ) * I, (q.y : ℂ) + (q.z : ℂ) * I)

/-- Two numbers added part by part. -/
def add4 (a b : Num4) : Num4 := ⟨a.r + b.r, a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- A number's reverse. -/
def neg4 (a : Num4) : Num4 := ⟨-a.r, -a.x, -a.y, -a.z⟩

/-- The complex determinant of two pairs: nought exactly when one is a complex multiple of the other. -/
def det2 (w w' : ℂ × ℂ) : ℂ := w.1 * w'.2 - w.2 * w'.1

/-- A pair times a complex number, part by part. -/
def cm (c : ℂ) (w : ℂ × ℂ) : ℂ × ℂ := (c * w.1, c * w.2)

end APFOne.SibsCarryingByComplexMultiples
