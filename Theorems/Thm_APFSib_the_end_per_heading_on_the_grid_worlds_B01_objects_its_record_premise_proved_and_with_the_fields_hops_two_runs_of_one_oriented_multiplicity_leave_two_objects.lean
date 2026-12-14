/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_end_per_heading_on_the_grid_worlds_B01_objects_its_record_premise_proved_and_with_the_fields_hops_two_runs_of_one_oriented_multiplicity_leave_two_objects
title: The end per heading on the grid world's B01 objects, its record premise proved; and with the field's hops,
 two runs of one oriented multiplicity leave two objects
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:11: "Yes", to this seat's question of 20:06 (build the per-heading instance
 of rows 538 and 540 against a B01 class of the grid world, so the record premise is proved, not supplied). Used:
 B01's class (APFB01.physicalClass) and the whole-word budgeted class (APFPaper1.Continuation.Cont), as rows 538
 and 540 use them; the grid world (APFPaper6.MarkGrid: St, step, resource, calibration, cap, InClass, gain,
 onlyAt, ahead, behind; a_gain_is_in_the_class_iff); this packet's nineteenth file (calibration loses nothing;
 every place of a calibrated field holds a family of held rings), twenty-eighth files (runField, reach, carried,
 hopDrawing, revHop; a run carries a number at one place to the place it reaches; behind is ahead undone) and
 thirty-first files (onHeading; one number at a place exactly when each heading's family has one oriented
 multiplicity). Basis line: built against master 76b2c9b, BASIS 58; bears on rows 538 and 540 at the grid, record
 156's exits, call 7 at the grid and G′'s last item; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (grid_states_whose_families_have_one_oriented_multiplicity_on_each_heading_at_every_place_are_one_object) The
    end per heading on the grid world's B01 objects: two states with one record, whose fields hold at every place
    families of rings with, on each heading, one oriented multiplicity, are one state, so they have one profile
    and are one B01 object. The record premise is proved, not supplied.
 2. (every_grid_state_holds_at_every_place_a_family_of_held_rings) Every state of the grid world holds such
    families at every place.
 3. (with_against_and_against_with_come_back_with_one_oriented_multiplicity) Along one axis, with-against and
    against-with come back to their start, and have one oriented multiplicity.
 4. (with_against_and_against_with_carry_1_to_different_sides) From 1 at a place, with-against leaves the field
    there on the side against the axis, and against-with on the side with it.
 5. (a_making_tells_the_two_apart) A making on the side with the axis at that place runs, in budget, after
    against-with and not after with-against.
 6. (runs_of_one_oriented_multiplicity_can_leave_two_objects) So with the field's hops taken as row 540's hops, D-OM
    on runs fails: the two runs have one oriented multiplicity and come back to one place, yet leave two B01
    objects of the grid world.
note: What it shows. The ends at a place and at one tally hold on the grid world's own B01 objects, read per
 heading, with their record premise proved: the state is its records and its field, and the field is fixed by
 the oriented multiplicity of each heading's family at every place (1, 2). The grid's end, row 540, does not
 instantiate with the field's hops: where a run lands is fixed by its oriented multiplicity (packet 28), but what
 it carries is not, since the relay keeps a side that depends on the order of the hops (3 to 6). So the grid world's
 places are positions where numbers sit, read off runs, not B01 objects of its states; G′'s last item ("that the
 world's B01 places are these places") is answered no, for the field world. Not by this file: an instance of row
 540 with places as positions; that the field's hops are no fragment of the world (its ticks are their sums); the
 tied grid's joint field. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_read_per_heading_a_family_of_rings_is_two_families_of_contexts_of_one_ring_the_masters_end_at_a_place_applies_and_contexts_of_two_rings_miss_some_run_families
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks

set_option autoImplicit false

namespace APFSib.MobiusOccupant.GridEnds

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOccupant.AnyRings APFOriented
open APFSib.MobiusOccupant.SumOverRuns APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.RingsAsFields
open APFSib.MobiusOccupant.Bridge APFSib.MobiusOccupant.PerHeading

/-- 1. **The end per heading, on the grid world's B01 objects, its record premise proved.** Two states of the grid
world with one record, whose fields hold at every place families of rings that have, on each heading, one oriented
multiplicity, are one state; so they have one profile and are one B01 object of the grid world. -/
theorem grid_states_whose_families_have_one_oriented_multiplicity_on_each_heading_at_every_place_are_one_object
    (C : NNReal) (g : Fin 3) (x x' : APFPaper6.MarkGrid.St) (hrec : x.1 = x'.1)
    (F F' : V3 → List (Fin 2 × APFPaper5.K1.SideAndRing.St))
    (hF : ∀ p, placeNum (numN (ringsTally (F p))) = calib x.2 p)
    (hF' : ∀ p, placeNum (numN (ringsTally (F' p))) = calib x'.2 p)
    (h : ∀ p k, omult oppN (tallyN (onHeading k (F p))) = omult oppN (tallyN (onHeading k (F' p)))) :
    x = x' ∧
      (∀ w, Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
        (APFPaper6.MarkGrid.cap C) g x w ↔
        Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
          (APFPaper6.MarkGrid.cap C) g x' w) ∧
      APFB01.physicalClass (Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
          (APFPaper6.MarkGrid.cap C) g) x =
        APFB01.physicalClass (Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource
          APFPaper6.MarkGrid.calibration (APFPaper6.MarkGrid.cap C) g) x' := by
  have hfield : x.2 = x'.2 := by
    funext p
    apply scaleNum_onePlusI_injective
    show calib x.2 p = calib x'.2 p
    rw [← hF p, ← hF' p]
    exact (one_number_at_a_place_exactly_when_each_headings_family_has_one_oriented_multiplicity _ _).2 (h p)
  have e : x = x' := Prod.ext hrec hfield
  subst e
  exact ⟨rfl, fun _ => Iff.rfl, rfl⟩

/-- 2. Every state of the grid world holds, at every place, a family of held rings whose number is its calibrated
field there. -/
theorem every_grid_state_holds_at_every_place_a_family_of_held_rings (x : APFPaper6.MarkGrid.St) :
    ∃ F : V3 → List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ p, ∀ m ∈ F p, APFPaper5.K1.SideAndRing.held m.2) ∧ ∀ p, placeNum (numN (ringsTally (F p))) = calib x.2 p := by
  have hex := every_place_of_a_calibrated_field_holds_a_family_of_held_rings x.2
  choose F hF using hex
  exact ⟨F, fun p => (hF p).1, fun p => (hF p).2⟩

/-- 3. Along one axis, with-against and against-with come back to the place they start from, and their drawings
have one oriented multiplicity. -/
theorem with_against_and_against_with_come_back_with_one_oriented_multiplicity (c : V3) :
    reach [((0 : Fin 3), true), (0, false)] c = c ∧ reach [((0 : Fin 3), false), (0, true)] c = c ∧
      omult revHop (hopDrawing [((0 : Fin 3), true), (0, false)]) =
        omult revHop (hopDrawing [((0 : Fin 3), false), (0, true)]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [reach, if_true, Bool.false_eq_true, if_false]
    exact ((behind_is_ahead_undone 0 (ahead 0 c) c).1.2 rfl)
  · simp only [reach, if_true, Bool.false_eq_true, if_false]
    exact ((behind_is_ahead_undone 0 (behind 0 c) c).2.2 rfl)
  · have hp : [((0 : Fin 3), true), (0, false)].Perm [((0 : Fin 3), false), (0, true)] := List.Perm.swap _ _ _
    funext h
    simp only [omult, hopDrawing, hp.count_eq]

/-- 4. From the number 1 at a place, with-against leaves the field there on the side against the axis, and
against-with on the side with it. -/
theorem with_against_and_against_with_carry_1_to_different_sides (c : V3) :
    runField [((0 : Fin 3), true), (0, false)] (onlyAt c ⟨1, 0, 0, 0⟩) = onlyAt c ⟨0, 0, 1, 0⟩ ∧
      runField [((0 : Fin 3), false), (0, true)] (onlyAt c ⟨1, 0, 0, 0⟩) = onlyAt c ⟨0, 1, 0, 0⟩ := by
  obtain ⟨e1, e2, -⟩ := with_against_and_against_with_come_back_with_one_oriented_multiplicity c
  constructor
  · rw [a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches, e1]
    congr 1
  · rw [a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches, e2]
    congr 1

/-- 5. A making on the side with the axis at that place runs, in budget, after against-with and not after
with-against. -/
theorem a_making_tells_the_two_apart (C : NNReal) (hC : 1 ≤ C) (g : Fin 3) (c : V3) (rec : APFPaper6.MarkGrid.Rc → Bool) :
    APFPaper6.MarkGrid.InClass C g (rec, onlyAt c ⟨0, 1, 0, 0⟩) (gain c g true) ∧
      ¬ APFPaper6.MarkGrid.InClass C g (rec, onlyAt c ⟨0, 0, 1, 0⟩) (gain c g true) := by
  constructor
  · rw [APFPaper6.MarkGrid.a_gain_is_in_the_class_iff]
    refine ⟨?_, hC⟩
    show APFPaper6.MarkWorld.SideOpen true (onlyAt c ⟨0, 1, 0, 0⟩ c)
    simp only [onlyAt, if_true]
    exact Or.inr (by decide)
  · rw [APFPaper6.MarkGrid.a_gain_is_in_the_class_iff]
    rintro ⟨ho, -⟩
    change APFPaper6.MarkWorld.SideOpen true (onlyAt c ⟨0, 0, 1, 0⟩ c) at ho
    simp only [onlyAt, if_true] at ho
    rcases ho with h | h <;> exact h rfl

/-- 6. **So D-OM on runs fails with the field's hops as hops.** With-against and against-with have one oriented
multiplicity and come back to one place, yet the states they leave are two B01 objects of the grid world. -/
theorem runs_of_one_oriented_multiplicity_can_leave_two_objects (C : NNReal) (hC : 1 ≤ C) (g : Fin 3) (c : V3)
    (rec : APFPaper6.MarkGrid.Rc → Bool) :
    omult revHop (hopDrawing [((0 : Fin 3), true), (0, false)]) =
        omult revHop (hopDrawing [((0 : Fin 3), false), (0, true)]) ∧
      APFB01.physicalClass (Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
          (APFPaper6.MarkGrid.cap C) g) (rec, runField [((0 : Fin 3), true), (0, false)] (onlyAt c ⟨1, 0, 0, 0⟩)) ≠
        APFB01.physicalClass (Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource
          APFPaper6.MarkGrid.calibration (APFPaper6.MarkGrid.cap C) g)
          (rec, runField [((0 : Fin 3), false), (0, true)] (onlyAt c ⟨1, 0, 0, 0⟩)) := by
  refine ⟨(with_against_and_against_with_come_back_with_one_oriented_multiplicity c).2.2, ?_⟩
  obtain ⟨e1, e2⟩ := with_against_and_against_with_carry_1_to_different_sides c
  rw [e1, e2]
  intro h
  have hr := (Equivalence.eqvGen_iff
    (r := fun a b : APFPaper6.MarkGrid.St => Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource
      APFPaper6.MarkGrid.calibration (APFPaper6.MarkGrid.cap C) g a =
      Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
        (APFPaper6.MarkGrid.cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact h)
  have hw := congrFun hr (gain c g true)
  obtain ⟨yes, no⟩ := a_making_tells_the_two_apart C hC g c rec
  have yes' : Cont APFPaper6.MarkGrid.step APFPaper6.MarkGrid.resource APFPaper6.MarkGrid.calibration
      (APFPaper6.MarkGrid.cap C) g (rec, onlyAt c ⟨0, 1, 0, 0⟩) (gain c g true) := yes
  rw [← hw] at yes'
  exact no yes'

end APFSib.MobiusOccupant.GridEnds
