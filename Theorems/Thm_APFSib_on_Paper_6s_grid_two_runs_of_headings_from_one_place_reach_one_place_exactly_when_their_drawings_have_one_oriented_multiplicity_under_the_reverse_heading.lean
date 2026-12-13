/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_on_Paper_6s_grid_two_runs_of_headings_from_one_place_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity_under_the_reverse_heading
title: On Paper 6's grid, two runs of headings from one place reach one place exactly when their drawings have one
 oriented multiplicity under the reverse heading
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 22:27 ("Yes"), to Sib's offer to check call G (the held draft of 22:17)
 against the grid world as Paper 6 has it. A direction, not a ruling. Used: the master's Paper 6 grid with three
 directions (V3, Heading, headVec, stepTo3), omult (row 517); this packet's revHeading and headingDrawing.
status: PROVED (standard axioms at most). No definitions.
statement: in words.
 1. The reverse of a heading undoes itself, moves every heading, and points the other way.
 2. On Paper 6's grid the place a run of headings reaches is the start moved, along each axis, by how often the run
    goes along it less how often against it.
 3. So two runs of headings from one place reach one place exactly when their drawings have one oriented
    multiplicity under the reverse heading.
note: What it shows. Paper 6's model of the grid is the raw form of the hops drawn, a hop back drawing the reverse
 heading: call G of the held draft holds of it, with six headings as three marks and their twins. This is row 370's
 sentence (a place is told apart only by the oriented count of the hops to it), said of Paper 6's model and in the
 raw form's words; row 370 and its control (without orientation, the eight corners of a cube) were the builder's on
 4 December. Record 107 says the grid is to be derived, not ruled; so G is a check of the model, not a candidate for
 a ruling. Not shown: that the occupant's places are Paper 6's places. No count change is claimed. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheReverseOfAHeadingOfPaper6sGridAndTheDrawingOfARunOfHeadings

set_option autoImplicit false

namespace APFSib.MobiusOccupant.PaperSixGrid

open APFPaper6.TurnRule3 APFOriented

/-- 1. The reverse of a heading undoes itself and moves every heading; its direction is minus the heading's. -/
theorem the_reverse_heading (h : Heading) :
    revHeading (revHeading h) = h ∧ revHeading h ≠ h ∧
      headVec (revHeading h) = ⟨-(headVec h).x, -(headVec h).y, -(headVec h).z⟩ := by
  cases h <;> refine ⟨rfl, by decide, ?_⟩ <;> rfl

/-- 2. **On Paper 6's grid the place a run of headings reaches is the start moved by the run's oriented counts**:
along each axis, how often the run goes along it less how often against it. -/
theorem the_place_a_run_of_headings_reaches (a : V3) (w : List Heading) :
    w.foldr (fun h p => stepTo3 p h) a =
      ⟨a.x + omult revHeading (headingDrawing w) .px, a.y + omult revHeading (headingDrawing w) .py,
        a.z + omult revHeading (headingDrawing w) .pz⟩ := by
  induction w with
  | nil => simp [omult, headingDrawing]
  | cons h w ih =>
    rw [List.foldr_cons, ih]
    cases h <;> simp [stepTo3, headVec, omult, headingDrawing, revHeading] <;> ring_nf

/-- 3. **On Paper 6's grid, two runs of headings from one place reach one place exactly when their drawings have one
oriented multiplicity under the reverse heading.** So the grid of Paper 6's model is the raw form of the hops drawn,
a hop back drawing the reverse heading. -/
theorem two_runs_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity (a : V3)
    (w w' : List Heading) :
    w.foldr (fun h p => stepTo3 p h) a = w'.foldr (fun h p => stepTo3 p h) a ↔
      omult revHeading (headingDrawing w) = omult revHeading (headingDrawing w') := by
  rw [the_place_a_run_of_headings_reaches, the_place_a_run_of_headings_reaches]
  constructor
  · intro e
    simp only [V3.mk.injEq, add_right_inj] at e
    obtain ⟨ex, ey, ez⟩ := e
    have neg : ∀ u : List Heading, ∀ h, omult revHeading (headingDrawing u) (revHeading h) =
        -omult revHeading (headingDrawing u) h := fun u h => by
      simp only [omult, (the_reverse_heading h).1]; ring
    funext h
    cases h
    · exact ex
    · have := neg w .px; have := neg w' .px; simp_all [revHeading]
    · exact ey
    · have := neg w .py; have := neg w' .py; simp_all [revHeading]
    · exact ez
    · have := neg w .pz; have := neg w' .pz; simp_all [revHeading]
  · intro e
    rw [e]

end APFSib.MobiusOccupant.PaperSixGrid
