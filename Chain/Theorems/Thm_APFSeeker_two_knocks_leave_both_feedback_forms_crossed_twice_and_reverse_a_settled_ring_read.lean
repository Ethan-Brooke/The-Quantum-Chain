/-
APF Foundation Ledger — theorem candidate, 2026-12-10.
name: APFSeeker_two_knocks_leave_both_feedback_forms_crossed_twice_and_reverse_a_settled_ring_read
title: Two literal double crosses and the positive cell-four test of a settled ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Double106 literal and heldTest, the original single-ring update and Builder row 611 cell tests.
status: Scope statement on the supplied original world of trial 091.
statement: Both feedback terms grow. On the settled original sector the old-key cell-four reading flips.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockScopeAndTheOuterFormObserver
import Definitions.Def_APFSeeker_SharedWordsFromWire82
import Theorems.Thm_APFSeeker_two_coupled_knocks_preserve_all_mark_readings_exactly_for_two_fixed_rings
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false
open APFMark.Inside APFOne APFOne.TurnWriter APFOne.OccupiedFlight APFPaper6 LawsOfForm
open APFMark.Wired
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)
namespace Seeker.Double106
theorem feedback (x : Room) :
    (afterTwo x).2.2 0 = Form.cross (.cross (x.2.2 0)) ∧
    (afterTwo x).2.2 9 = Form.cross (.cross (x.2.2 9)) := ⟨rfl,rfl⟩

theorem values (x : Room) :
    value ((afterTwo x).2.2 0) = value (x.2.2 0) ∧
    value ((afterTwo x).2.2 9) = value (x.2.2 9) := by
  rw [(feedback x).1,(feedback x).2]
  simp [value]
theorem twoCrossNe (f : Form) : Form.cross (.cross f) ≠ f := by
  intro e
  have h := congrArg height e
  change height f + 1 + 1 = height f at h
  omega

theorem literal (x : Room) :
    (afterTwo x).2.2 0 ≠ x.2.2 0 ∧ (afterTwo x).2.2 9 ≠ x.2.2 9 ∧ (afterTwo x).2 ≠ x.2 := by
  have a := (feedback x).1; have b := (feedback x).2
  exact ⟨a ▸ twoCrossNe _, b ▸ twoCrossNe _, fun eq => twoCrossNe (x.2.2 0)
    (a.symm.trans (congrArg (fun m : Memory => m.2 0) eq))⟩
theorem ringReading (g : APFPaper6.TiedGrid.St) :
    value (ringExample.2 2) = true ∧ value ((afterTwo (g,ringExample)).2.2 2) = false := by
  constructor
  · rfl
  · change value ((knockFirst (knockSecond (knockFirst (knockSecond ringExample)))).2 2) = false
    decide +kernel
/-- With the actual held guard the first ring reverses its fourth internal cell. -/
theorem heldBit (x : Room) (h : Seeker.Joint082.settled82 x.2) :
    value ((afterTwo x).2.2 4) = !(value (x.2.2 4)) := by
  have proj (m : APFMark.Inside.St twoModulators) :
      readsCell (firstOf (knockFirst (knockSecond m))) =
        APFPaper5.K1.SideAndRing.knock (readsCell (firstOf m)) := by
    rw [(a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part _).1,
      (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part _).2,
      a_knock_given_the_cell_reads_as_the_archives_knock]
  have read : ∀ z : APFPaper5.K1.SideAndRing.St, APFPaper5.K1.SideAndRing.held z →
      (APFPaper5.K1.SideAndRing.knock (APFPaper5.K1.SideAndRing.knock z)).2 3 = !(z.2 3) := by
    unfold APFPaper5.K1.SideAndRing.held
    decide +kernel
  change (readsCell (firstOf (knockFirst (knockSecond (knockFirst (knockSecond x.2)))))).2 3 = _
  rw [proj,proj]
  exact read _ h.1

/-- The settled first ring's cell-four test distinguishes the original endpoints
and uses only the original keys. -/
theorem heldTest (C : NNReal) (x : Room) (h : Seeker.Joint082.settled82 x.2) :
    (InClass C gTwo x ⟨gTwo,cellTest90 4⟩ ↔ ¬InClass C gTwo (afterTwo x) ⟨gTwo,cellTest90 4⟩) ∧
    charge (cellTest90 4) ⊆ keys := by
  have bit := heldBit x h
  change value ((afterTwo x).2.2 4) = !(value (x.2.2 4)) at bit
  exact ⟨(cellTestRuns90 C x 4).trans (((by decide : ∀ b : Bool, b = true ↔ ¬(!b) = true) _).trans
    (not_congr ((cellTestRuns90 C (afterTwo x) 4).trans (congrArg (fun v => v = true) bit).to_iff).symm)),
    cellTestKeys90 4⟩
end Seeker.Double106
