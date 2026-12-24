/-
name: APFSeeker_At_every_width_the_same_word_runs_on_rings_made_of_raw_marks_to_the_same_outputs_and_records_with_the_same_paid_futures_as_on_any_making
title: At every width the same word runs on rings made of raw marks to the same outputs and records with the same paid futures as on any making
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 onMarks, onto, profiles: from a matching state, and for every batch.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_BatchesOfEndsMadeOfRawMarks
import Theorems.Thm_APFSeeker_The_reference_members_of_370_are_the_idle_runs_of_a_K2_question_between_the_ends_that_match_once_in_the_same_order_so_the_question_keeps_their_count_already
import Theorems.Thm_APFSib_whatever_the_held_rings_of_two_rebuilt_occupants_are_made_of_at_each_number_of_rings_their_objects_are_the_same_set_of_continuation_profiles

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw373

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

/-- At every width the *same whole word* can run to the same observed
    state on held marks. The construction works with a nonempty book. -/
theorem onMarks (m : Made) (x : StM m n) :
    ∃ y : StM ofMarks n, seen ofMarks y = seen m x ∧
    CtM ofMarks δ C n y = CtM m δ C n x ∧
    ∀ {k : ℕ} (w : Word Fr n k) (x' : StM m k), Executes (stepM m) w x x' →
      ∃ y' : StM ofMarks k, Executes (stepM ofMarks) w y y' ∧
        seen ofMarks y' = seen m x' ∧ CtM ofMarks δ C k y' = CtM m δ C k x' := by
  obtain ⟨y,eq,p⟩ := APFSib.OnlyOne.each_state_has_its_like m ofMarks δ C n x
  refine ⟨y,eq,p,?_⟩
  intro k w x' go
  have h := a_run_is_seen_as_a_run m w x x' go
  rw [← eq] at h
  obtain ⟨y',hy',e⟩ := a_run_seen_is_the_sight_of_a_run ofMarks w y _ h
  exact ⟨y',hy',e,by rw [what_can_follow_is_read_off_the_outputs,
    what_can_follow_is_read_off_the_outputs,e]⟩

theorem onto (p : Batch n) : ∃ xs : RawBatch n, readList xs = p := by
  have h : ∀ v : Outs n, ∃ x : ofMarks.X n, readRaw x = v := by
    intro v
    obtain ⟨x,_,hx⟩ := every_combination ofMarks n v
    exact ⟨x,hx⟩
  choose f hf using h
  refine ⟨(p.1.map f,p.2),?_⟩
  simp [readList,List.map_map,Function.comp_def,hf]

/-- Exact paid profiles, at the same unit and budget, for the actual marks. -/
theorem profiles (m : Made) (g : ℕ) :
    Set.range (CtM m δ C g) = Set.range (CtM ofMarks δ C g) :=
  APFSib.OnlyOne.there_is_only_one m ofMarks δ C g

end Seeker.Raw373
