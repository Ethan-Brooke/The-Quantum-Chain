/-
name: APFSib_ContextsAndFamiliesDrawnInModulatorsTheirDrawingTheirNumberAndALinkAsTheSettledModulatorsItCarries
title: Contexts and families drawn in modulators, their drawing, their number, and a link as the settled modulators it carries
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: SUPPLIED definitions.
statement: in words.
 DrawnCtx: a context drawn in modulators, a settled one for each ring. outsAt: its outputs, marks 3 and 7 of each. sideBySide: a family of them, no member repeated. drawingOf: at each
 ring, how often each pair of outputs stands there. numberOf: a family's number, off its drawing. runsOfRing, runsAcross, crossingOf: a link as the settled modulators it carries, the
 merged runs it is crossed by, and what crossing it does. Reached: what a list of such contexts, side by side, can have for its number.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 The number is a name for a count of marks 3 and 7. That it is what the questions tell is proved in the row that follows.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOccupantDrawnInModulatorsItsListOfOutputsReadAgainstTheReferenceItsTasksItsProtocolsAndWhatK1SaysOfIt
import Theorems.Thm_APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings
import Theorems.Thm_APFBuilder_On_held_rings_the_ends_of_the_circle_and_the_field_and_the_older_K5_end_hold_with_no_premise_on_links_or_places_or_axes_and_three_questions_settle_what_two_rings_hold

set_option autoImplicit false

namespace APFSib.OnMarks

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt Matrix

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived658

variable {n : ℕ}

/-- A context drawn in marks: a settled modulator for each ring. -/
abbrev DrawnCtx (n : ℕ) : Type := Fin n → MarkRing

/-- Its outputs: marks 3 and 7 of each. -/
def outsAt (x : DrawnCtx n) : Outs n := fun p => outR (x p.1) p.2

/-- A family of them, side by side, no member repeated. -/
noncomputable def sideBySide (F : Finset (DrawnCtx n)) : List (Outs n) := F.toList.map outsAt

/-- The two signs of a settled modulator, as one whole Gaussian number. -/
def signsOf (z : MarkRing) : GaussianInt := ⟨signZ (outR z false), signZ (outR z true)⟩

/-- A family's drawing: at each ring, how often each pair of outputs stands there. -/
def drawingOf (F : Finset (DrawnCtx n)) : Fin n × Bool × Bool → ℕ := fun v => (F.filter fun x => outR (x v.1) false = v.2.1 ∧ outR (x v.1) true = v.2.2).card

/-- A family's number, off its drawing: each pair's signs, as often as the pair stands there. -/
def numberOf (F : Finset (DrawnCtx n)) : Fin n → GaussianInt := fun r => ∑ ab : Bool × Bool, (drawingOf F (r, ab) : GaussianInt) * ⟨signZ ab.1, signZ ab.2⟩

/-- The two runs that a settled modulator is crossed by, one for each of its outputs. -/
def runsOfRing (z : MarkRing) : Branch 1 := [knocks (if outR z false then 2 else 0), knocks (if outR z true then 3 else 1)]

/-- A link, as the settled modulators it carries, and the merged runs it is crossed by. -/
def runsAcross (l : List MarkRing) : Branch 1 := l.flatMap runsOfRing

/-- To cross the link is to multiply by its number, its modulators' signs added up. -/
def crossingOf (l : List MarkRing) : GaussianInt →+ GaussianInt := AddMonoidHom.mulLeft (l.map signsOf).sum

/-- What a list of drawn contexts, side by side, can have for its number. A drawing may stand in the list more than once. -/
def Reached (v : Fin n → ℂ) : Prop := ∃ F : List (DrawnCtx n), famNum (F.map outsAt) = v

end APFSib.OnMarks
