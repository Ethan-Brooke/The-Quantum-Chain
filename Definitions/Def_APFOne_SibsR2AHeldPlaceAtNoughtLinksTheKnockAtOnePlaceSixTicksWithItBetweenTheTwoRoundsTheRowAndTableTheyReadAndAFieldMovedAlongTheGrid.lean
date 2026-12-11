/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_SibsR2AHeldPlaceAtNoughtLinksTheKnockAtOnePlaceSixTicksWithItBetweenTheTwoRoundsTheRowAndTableTheyReadAndAFieldMovedAlongTheGrid
title: Sib's R2, in tree form: a knock at one place only, three ticks of a round, nought links, six ticks at nought
 links with one place knocked between the two rounds, the row and the table that run reads at the origin, and a field
 moved along the grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:08 Pacific: "Yes, need to get this on the tree". A
 direction; not a ruling. Sib's check files R2Held.lean (96630cd8…d47b) and R2Derive.lean (a9599685…3eda), in her
 package sib_R2Check_on_the_field_of_marks_2026-12-07.zip, built at this seat with her results. Her definitions are
 carried here word for word, in this seat's namespace, so that the theorem file beside this one holds none.
status: SUPPLIED definitions, Sib's typing choices, none ruled. heldTable is scaled as the bridge scales six ticks.
statement: definitions only, and no claim.
 1. knockAt q ψ: the field with the place q turned by the unit and every other place as it was. It is row 477's
    stepAt with the knock.
 2. threeTicks: the ticks along the second, third and first axes. noLinks: every link nought.
 3. heldRun q ψ: three ticks at nought links, then the knock at q alone, then three more.
 4. heldRow: what heldRun at (-1, -1, -1) leaves at the origin on the side with the axis, from e1 and from e2 held
    at the origin. heldTable: one sixty-fourth of the row times its adjoint.
 5. shiftBy d ψ: the field moved along the grid by d.
note: Beside the chain, not under it: the table is read through the bridge, which is the check route of 2 December.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFOne_OneWaysWordsThroughLinksAndTheWordsAtAPlaceWithOneLinkOfCountOneForOneWayAndTheJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge

namespace APFOne.HeldPlace

/-- A knock at one place only. -/
def knockAt (q : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => if p = q then iTurn (ψ p) else ψ p

/-- Three ticks, one round of the axes. -/
def threeTicks : List OneStep := [.tick 1, .tick 2, .tick 0]

/-- Nought links. -/
def noLinks : APFOne.Quarter.LinksQ := fun _ _ => 0

/-- Six ticks at nought links, with the place q knocked alone between the two rounds. -/
def heldRun (q : V3) (ψ : V3 → Num4) : V3 → Num4 :=
  runThrough noLinks threeTicks (knockAt q (runThrough noLinks threeTicks ψ))

/-- The row the held word reads at the origin on the side with the axis, from e1 and e2 held at the origin. -/
def heldRow : Fin 2 → ℂ :=
  ![cpart true (heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩),
    cpart true (heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩)]

/-- The held word's table, scaled as the bridge scales six ticks. -/
noncomputable def heldTable : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (((1 : ℝ) / (2 : ℝ) ^ 6 : ℝ) : ℂ) * outer heldRow i j

/-- The field moved along the grid by `d`. -/
def shiftBy (d : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ ⟨p.x - d.x, p.y - d.y, p.z - d.z⟩

end APFOne.HeldPlace
