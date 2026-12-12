/-
APF Foundation Ledger — theorem node (Sib, counting pass 15, 2026-12-11; not gated, not reviewed)
name: APFSib_from_first_principles_a_distinctions_two_sides_are_two_places_and_a_value_passes_between_places_one_step_per_passing_so_the_re_entering_mark_is_the_knock
title: From first principles: a distinction's two sides are two places, and a value passes between places one step per passing, so the re-entering mark is the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 10:07 ("no - derive this from first principals - the calls will rest on this not
 the other way around"). Built on the master's knock (record 122) and this packet's definition file of pass 15.
status: PROVED (standard axioms).
statement: (1) Read in steps on its two sides, the re-entering mark steps by the knock. (2) Unfolded in time, each of
 its two relations holds across one step: the outside now is the inside one step before, crossed; the inside now is
 the outside one step before. (3) Every run of it has a step where its two sides differ. (4) With its two sides
 taken as one place, the form is the clock and its sides never differ: the distinction is not drawn.
note: The first principles, and the direction of resting. Two sentences, both of the calculus's own kind:
 FP1, a distinction's two sides are two places, each reached from the other only across the distinction (Laws of
 Form's definition of distinction, paraphrased); FP2, time is passing: a value is had at a place only by passing
 from a place it reads, and one passing is one step (a step is the time of one passing, so no leg is instant and none
 lingers). From these, read on the mark that re-enters its own space: items 1 and 2 give the ruling of 10:01 (each
 leg a step) by construction; counting pass 14 item 2 then gives that the inside is more than the outside; counting
 pass 13 gives the square root (call 43); pass 10 per run, the four pairs; pass 11, both clauses as one. Item 4 is
 why FP1 is needed: without two places the re-entering mark is the clock and its sides never differ, which the
 calculus's distinction does not allow. Counting pass 14 item 0 is why FP2 is needed: read at one instant, the
 re-entering mark has no value. So the ruling of 10:01 and call 43 rest on FP1 and FP2, not the other way round.
 Whether FP1 and FP2 are taken as the foundation, and in these words, is the author's to rule.
 WITHDRAWN IN PART, 2026-12-11 10:12, on the author's word: "time is not in the foundation". FP2 is withdrawn;
 counting pass 16 derives the same knock with no time, as a change of standpoint along the form's loop.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AFormReadInStepsPlacesEachReadingOnePlaceCrossedOrNotAsItWasTheReEnteringMarkOnItsTwoSidesAndItsSidesAsOnePlace
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace APFSib.FormInSteps

open APFPaper5.K2.RunOfKnocks

/-- **1. Read in steps on its two sides, the re-entering mark steps by the knock:** each leg is one step because
each place takes, at each step, the value of the place it reads as it was. -/
theorem the_re_entering_mark_read_in_steps_steps_by_the_knock (v : Fin 2 → Bool) :
    (reEnteringMark.step v 0, reEnteringMark.step v 1) = knock (v 0, v 1) := by
  simp [Form.step, reEnteringMark, knock]

/-- **2. Unfolded in time, its two relations hold each across one step:** the outside now is the inside one step
before, crossed; the inside now is the outside one step before. -/
theorem unfolded_in_time_each_relation_of_the_re_entering_mark_holds_across_one_step (v : ℕ → Fin 2 → Bool)
    (hrun : ∀ t, v (t + 1) = reEnteringMark.step (v t)) :
    ∀ t, v (t + 1) 0 = !v t 1 ∧ v (t + 1) 1 = v t 0 := by
  intro t; rw [hrun]; simp [Form.step, reEnteringMark]

/-- **3. Every run of it has a step at which its two sides differ.** -/
theorem every_run_of_the_re_entering_mark_has_a_step_where_its_sides_differ (v : Fin 2 → Bool) :
    ∃ n : Fin 4, (reEnteringMark.step^[n] v) 0 ≠ (reEnteringMark.step^[n] v) 1 := by
  have key : ∀ a b : Bool, ∃ n : Fin 4,
      (reEnteringMark.step^[n] (fun p => if p = 0 then a else b)) 0 ≠
        (reEnteringMark.step^[n] (fun p => if p = 0 then a else b)) 1 := by decide
  obtain ⟨n, hn⟩ := key (v 0) (v 1)
  refine ⟨n, ?_⟩
  have hv : (fun p : Fin 2 => if p = 0 then v 0 else v 1) = v := by
    funext p; match p with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rwa [hv] at hn

/-- **4. With its two sides taken as one place, the form is the clock, and its two sides never differ: the
distinction is not drawn.** -/
theorem with_its_sides_as_one_place_the_form_is_the_clock_and_its_sides_never_differ (v : Unit → Bool)
    (s : Fin 2 → Unit) :
    sidesAsOne.step v () = !v () ∧ ∀ n : ℕ, (sidesAsOne.step^[n] v) (s 0) = (sidesAsOne.step^[n] v) (s 1) :=
  ⟨by simp [Form.step, sidesAsOne], fun _ => rfl⟩

end APFSib.FormInSteps
