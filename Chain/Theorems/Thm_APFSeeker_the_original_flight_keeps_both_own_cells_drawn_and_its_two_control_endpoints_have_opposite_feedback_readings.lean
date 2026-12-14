/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_original_flight_keeps_both_own_cells_drawn_and_its_two_control_endpoints_have_opposite_feedback_readings
title: Both original control endpoints keep the place readings and have opposite feedback
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 1 Supplement v9.28, original four-lap control 134 and the native mark wire and read.
statement: The common flight carries the mark memory. Both own cells read true, cell zero crosses, and the two positive probes preserve the full task on successful executions.
-/
import Definitions.Def_APFSeeker_TheTwoComplementaryNativeReadsOfTheOriginalFeedbackCell

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Return (satisfies)
open Seeker.Match128 (finished word key)
open Seeker.NativeFlight134 (endRoom advance flight)
open APFMark.Inside LawsOfForm

namespace Seeker.MarkControl135

noncomputable section
theorem flightMarks (x : Room) : (endRoom x).2 = x.2 := by
  have h (b : Bool) (n : ℕ) (u : Room) : (advance b n u).2 = u.2 := by
    induction n with
    | zero => rfl
    | succ k ih => exact (Prod.ext_iff.mp (FieldLap130.kept b _)).2.trans ih
  exact (h false 4 _).trans (h true 4 x)

theorem ownDrawn (hit : Bool) (i : Fin 2) : value ((cut hit).2.1 i) = true := by
  unfold cut
  rw [flightMarks]
  have drawn := APFSib.OriginalReEntry.the_original_word_draws_both_cells
    (Match128.written false named83).2 i
  cases hit
  · exact drawn
  · change value ((act knock (finished false named83)).2.1 i) = true
    rw [APFSib.OriginalReEntry.the_coupled_knock_keeps_the_own_cells]
    exact drawn

theorem feedback (hit : Bool) : value ((cut hit).2.2 0) = (if hit then !reference else reference) := by
  unfold cut
  rw [flightMarks]
  cases hit <;> rfl

theorem opened (x : Room) (want : Bool) (i : Fin 2) :
    value ((finish x want).2.1 i) = true ↔ value (x.2.2 0) = want := by
  cases want
  · change (!(value (x.2.2 0))) = true ↔ _
    cases value (x.2.2 0) <;> decide
  · rfl

theorem runs (x z : Room) (want : Bool) :
    Executes step (probe want) x z ↔ z = finish x want ∧ value (x.2.2 0) = want := by
  constructor
  · rintro ⟨a,⟨_,ha⟩,b,⟨guard,hb⟩,last⟩
    change b = z at last
    subst z; subst b; subst a
    exact ⟨rfl,(opened x want 0).1 guard⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(opened x want 0).2 h,rfl⟩,rfl⟩

theorem cost (want : Bool) : charge (probe want) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire want))) ∪
    (∅ ∪ ∅) ⊆ keys
  simpa only [Finset.union_empty] using Dispatch.wireCost (wire want)

theorem taskAfter (C : NNReal) (hr : Respects C) (hit want : Bool)
    (g : value ((cut hit).2.2 0) = want) (met : satisfies C hr (cut hit)) :
    satisfies C hr (finish (cut hit) want) := by
  have a : ReturnTest.agrees (finish (cut hit) want) (cut hit) := by
    refine ⟨rfl,fun i => ((opened _ _ i).2 g).trans (ownDrawn _ i).symm,?_⟩
    intro j; exact congrArg value (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims _ j)
  have eq : Return.cls C (finish (cut hit) want) = Return.cls C (cut hit) :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ a)
  intro t ht
  rw [eq]
  exact met t ht

end
end Seeker.MarkControl135
