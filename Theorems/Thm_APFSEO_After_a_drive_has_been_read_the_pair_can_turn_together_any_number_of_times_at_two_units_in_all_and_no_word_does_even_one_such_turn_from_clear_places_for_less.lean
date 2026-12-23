/-
name: APFSEO_After_a_drive_has_been_read_the_pair_can_turn_together_any_number_of_times_at_two_units_in_all_and_no_word_does_even_one_such_turn_from_clear_places_for_less
title: After a drive has been read the pair can turn together any number of times at two units in all, and no word does even one such turn from clear places for less
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. turns_run, turns_track, priced_run, two_units: the relative reading is as before.
 2. exact_price_floor, sharp: the least bill of one exact turn.
 3. comparison_intact: any translated comparison is allowed as before.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AnyNumberOfCommonTurnsAsOneWord
import Theorems.Thm_APFSEO_On_the_original_pair_the_first_drive_can_be_read_at_one_unit_and_put_back_as_it_was_so_that_every_word_may_follow_and_a_common_turn_after_it_brings_the_bill_to_two
import Definitions.Def_APFSEO_TheReadingOfADriveByChangingItOverWithAListedCell

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

theorem turns_run (n : ℕ) (z : Mem) :
    Executes APFMark.Words.step (turns n (.nil G)) z (moved^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,ih (moved z)⟩

theorem turns_track (n : ℕ) (z : Mem) (o : PairState) (t : tracks z o) :
    tracks (moved^[n] z) (cknock^[n] o) := by
  induction n with
  | zero => exact t
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact moved_tracks _ _ ih

theorem priced_run (n : ℕ) (z : Mem) (o : PairState) (t : tracks z o)
    (p : value (z.2 0) = true) :
    Executes APFMark.Words.step (probe (turns n (.nil G))) z (moved^[n] z) ∧
    WireCheck.follows z (probe (turns n (.nil G))) ∧
    tracks (moved^[n] z) (cknock^[n] o) ∧
    relative (raw (moved^[n] z)) = relative o := by
  have h := (probe_run _ _ _).mpr ⟨p,turns_run n z⟩
  have u := turns_track n z o t
  refine ⟨h,(APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr ⟨_,h⟩,u,?_⟩
  rw [raw_out _ _ u,co_rotate]

theorem two_units (n : ℕ) (w : W) :
    APFMark.Words.calibration G (charge (probe (turns (n+1) w))) = 2 := by
  rw [turns,combined]
  change (((Finset.univ : Finset (Fin 2)).card : ℕ) : NNReal) = 2
  simp

/-- Auditor's lower bound applies to every implementation of the exact raw turn
    starting with the indicated clear sides, without a condition on the intermediate states. -/
theorem exact_price_floor (z u : Mem) (h : clearSides z)
    (v : W) (e : Executes APFMark.Words.step v z u)
    (t : tracks u (cknock (place opposed))) : charge v = Finset.univ := by
  obtain ⟨r,hr,ho⟩ := t
  ext i
  refine iff_of_true (output_charge z u r hr v e i (h i) ?_) (Finset.mem_univ i)
  rw [ho]
  fin_cases i <;> unfold equalGates <;> decide

/-- The clear representative exists, gives a positive drive read, and already
    requires both places to rotate raw values once even if the probe is omitted. -/
theorem sharp :
    ∃ z : Mem, tracks z (place opposed) ∧ value (z.2 0) = true ∧
      (∀ (v : W) (u : Mem), Executes APFMark.Words.step v z u →
        tracks u (cknock (place opposed)) → charge v = Finset.univ) ∧
      (∃ v : W, Executes APFMark.Words.step v z (moved z) ∧
        tracks (moved z) (cknock (place opposed)) ∧ charge v = Finset.univ) := by
  obtain ⟨r,hr,h,ho⟩ := live_start
  have t : tracks (pack r) (place opposed) := ⟨r,hr,ho⟩
  refine ⟨pack r,t,?_,fun v u => exact_price_floor _ _ h v,
    jointStep (.nil G),turns_run 1 _,moved_tracks _ _ t,step_union _⟩
  rw [← drive_back _ _ t]
  rfl

/-- For any translated comparison the positive probe can be inserted at the
    start with exactly the same admission answer, including after the raw test. -/
theorem comparison_intact (z : Mem) (p : value (z.2 0) = true) (l : List (Fr 1 1)) :
    WireCheck.follows z (probe (program l)) ↔ WireCheck.follows z (program l) := by
  rw [all_suffixes,p]
  simp

end ReentryStudy
