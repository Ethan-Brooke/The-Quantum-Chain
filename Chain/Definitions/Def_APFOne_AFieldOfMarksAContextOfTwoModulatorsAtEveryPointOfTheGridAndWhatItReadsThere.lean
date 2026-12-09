/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFOne_AFieldOfMarksAContextOfTwoModulatorsAtEveryPointOfTheGridAndWhatItReadsThere
title: A field of marks: a context of two modulators at every point of the grid, and what it reads there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:15 Pacific: "Proceed", to this seat's step 1
 of 17:07: type the one world with a context of marks at every point, as record 107 asks. A direction; not a
 ruling. Record 107: a place is the family of contexts at a point; what is held there is held in contexts of
 marks; its neighbours are the places at the neighbouring points. Record 108: whether the world closes is left
 open. This seat's one world (APFOne, 26 to 28 November) puts the whole grid beside one context of two
 modulators, read at one pair of points (Agree). Two modulators read as the number of a place (26 November;
 its call held, 3 December).
status: SUPPLIED definitions, each a typing choice of this seat and none ruled: that the context of marks at a
 point is the context of two modulators, one context at each point; that what it reads there is what the two
 modulators read as; that a knock at a point is a knock of both modulators there; that the grid's field of one
 way's numbers is in step with the field of marks where it is what the marks read at every point. The family of
 contexts at a point (record 107) is not typed here: one context at each point is its least member.
statement: definitions only, and no claim.
contents: MarkField, readAt, knockAll, knockAt, shiftBy, Settled, InStep.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFPaper6_PairsOfWays3

set_option autoImplicit false

namespace APFOne.FieldOfMarks

open APFMark.Inside (St modulator knockIn cellIn readsCell numOfTwo)
open APFPaper6.TurnRule3 (V3 Num4)

/-- A field of marks: at every point of the grid, a context of two modulators, each in a state. -/
abbrev MarkField : Type := V3 → St modulator × St modulator

/-- What the field of marks reads at a point: the number its two modulators read as. -/
def readAt (m : MarkField) (p : V3) : Num4 := numOfTwo (m p).1 (m p).2

/-- A knock of both modulators at every point. -/
def knockAll (m : MarkField) : MarkField := fun p => (knockIn cellIn (m p).1, knockIn cellIn (m p).2)

/-- A knock of both modulators at one point, and nothing done at any other. -/
def knockAt (q : V3) (m : MarkField) : MarkField :=
  fun p => if p = q then (knockIn cellIn (m p).1, knockIn cellIn (m p).2) else m p

/-- The field of marks read from every point moved by `a`. -/
def shiftBy (a : V3) (m : MarkField) : MarkField := fun p => m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩

/-- Every ring of the field settled. -/
def Settled (m : MarkField) : Prop :=
  ∀ p, APFPaper5.K1.SideAndRing.held (readsCell (m p).1) ∧ APFPaper5.K1.SideAndRing.held (readsCell (m p).2)

/-- A field of the grid's numbers in step with a field of marks: at every point the grid's number is what the
marks there read as. -/
def InStep (F : V3 → Num4) (m : MarkField) : Prop := ∀ p, F p = readAt m p

end APFOne.FieldOfMarks
