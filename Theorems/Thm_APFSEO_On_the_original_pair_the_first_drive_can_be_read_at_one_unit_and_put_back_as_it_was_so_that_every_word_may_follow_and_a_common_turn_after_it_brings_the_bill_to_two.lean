/-
name: APFSEO_On_the_original_pair_the_first_drive_can_be_read_at_one_unit_and_put_back_as_it_was_so_that_every_word_may_follow_and_a_common_turn_after_it_brings_the_bill_to_two
title: On the original pair the first drive can be read at one unit and put back as it was, so that every word may follow, and a common turn after it brings the bill to two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. twice, probe_run, restored, all_suffixes: changed over, read, changed back.
 2. swap_cost, probe_union, probe_cost, step_union, combined: the bills.
 3. moved_tracks, probe_then_turn: the turn after it, where the drive has gone over.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheReadingOfADriveByChangingItOverWithAListedCell
import Theorems.Thm_APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn
import Definitions.Def_APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

theorem twice (z : Mem) : flipCell (flipCell z) = z := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

theorem probe_run (z u : Mem) (w : W) :
    Executes APFMark.Words.step (probe w) z u ↔
      value (z.2 0) = true ∧ Executes APFMark.Words.step w z u := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨a,rfl⟩,_,⟨_,rfl⟩,e⟩
    change Executes APFMark.Words.step w (flipCell (flipCell z)) u at e
    rw [twice] at e
    exact ⟨a,e⟩
  · rintro ⟨a,e⟩
    refine ⟨_,⟨trivial,rfl⟩,_,⟨a,rfl⟩,_,⟨trivial,rfl⟩,?_⟩
    change Executes APFMark.Words.step w (flipCell (flipCell z)) u
    rwa [twice]

theorem restored (z u : Mem) :
    Executes APFMark.Words.step (probe (.nil G)) z u ↔ value (z.2 0) = true ∧ z = u :=
  probe_run z u _

theorem all_suffixes (z : Mem) (w : W) :
    follows z (probe w) ↔ value (z.2 0) = true ∧ follows z w := by
  unfold WireCheck.follows
  rw [APFMark.Words.a_word_can_follow_exactly_when_it_runs,
      APFMark.Words.a_word_can_follow_exactly_when_it_runs]
  constructor
  · rintro ⟨u,h⟩
    exact ⟨((probe_run z u w).mp h).1,u,((probe_run z u w).mp h).2⟩
  · rintro ⟨a,u,h⟩
    exact ⟨u,(probe_run z u w).mpr ⟨a,h⟩⟩

theorem swap_cost : APFMark.Words.keptFrag G G G flipFrag = {0} := by
  ext i
  rw [flipFrag,APFMark.Words.what_a_wire_keeps,Finset.mem_singleton]
  change (∃ z : Mem, sideAt G.dims G.content i (flipCell z) ≠ sideAt G.dims G.content i z) ↔ _
  fin_cases i
  · let z : Mem := (fun _ => Form.blank,fun _ => Form.cross .blank)
    exact iff_of_true ⟨z,by unfold z; decide⟩ rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨z,h⟩
    exact h rfl

theorem probe_union (w : W) : charge (probe w) = {0} ∪ charge w := by
  change APFMark.Words.keptFrag G G G flipFrag ∪
    (APFMark.Words.keptFrag G G G (.read G 0) ∪
    (APFMark.Words.keptFrag G G G flipFrag ∪ charge w)) = _
  rw [swap_cost,APFMark.Words.a_reading_keeps_no_record]
  simp

theorem probe_cost : APFMark.Words.calibration G (charge (probe (.nil G))) = 1 := by
  rw [probe_union]
  change (((({0} : Finset (Fin 2)) ∪ ∅).card : ℕ) : NNReal) = 1
  simp

theorem moved_tracks (z : Mem) (o : PairState) (t : tracks z o) :
    tracks (moved z) (cknock o) := by
  have a := rActs _ _ (lActs _ _ t)
  rw [common_on_outputs,the_common_hold_is_the_common_knock] at a
  exact a

theorem step_union (w : W) : charge (jointStep w) = Finset.univ := by
  change APFMark.Words.keptFrag G G G left ∪
    (APFMark.Words.keptFrag G G G right ∪ charge w) = _
  rw [left_keeps,right_keeps]
  ext i
  fin_cases i
  · exact iff_of_true (Finset.mem_union_left _ (Finset.mem_singleton_self _)) (Finset.mem_univ _)
  · exact iff_of_true (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))) (Finset.mem_univ _)

theorem combined (w : W) : charge (probe (jointStep w)) = Finset.univ := by
  rw [probe_union,step_union]
  simp

theorem probe_then_turn (z : Mem) (o : PairState) (t : tracks z o) (p : value (z.2 0) = true) :
    Executes APFMark.Words.step (probe (jointStep (.nil G))) z (moved z) ∧
    follows z (probe (jointStep (.nil G))) ∧ value ((moved z).2 0) = false := by
  have e : Executes APFMark.Words.step (probe (jointStep (.nil G))) z (moved z) :=
    (probe_run _ _ _).mpr ⟨p,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨e,(APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr ⟨_,e⟩,?_⟩
  rw [← drive_back _ _ (moved_tracks z o t),toggled,drive_back z o t,p]
  rfl

end ReentryStudy
