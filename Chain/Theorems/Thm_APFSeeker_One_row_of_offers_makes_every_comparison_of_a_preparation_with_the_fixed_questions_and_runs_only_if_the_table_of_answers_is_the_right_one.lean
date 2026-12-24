/-
name: APFSeeker_One_row_of_offers_makes_every_comparison_of_a_preparation_with_the_fixed_questions_and_runs_only_if_the_table_of_answers_is_the_right_one
title: One row of offers makes every comparison of a preparation with the fixed questions and runs only if the table of answers is the right one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 full, admissible, exactRead: with the controls and the reference in the row.
note: P11 stays counted. The table is offered.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheRowOfOffersForOnePreparationAndATableOfAnswers
import Theorems.Thm_APFSeeker_For_one_preparation_the_loading_word_the_width_and_the_room_reached_are_the_same_whichever_of_the_fixed_questions_is_asked_after_it
import Theorems.Thm_APFSeeker_A_row_of_such_offers_on_one_service_runs_exactly_when_every_answer_offered_is_right_and_leaves_the_full_room_and_every_paid_future_as_they_were_at_three_units
import Definitions.Def_APFSeeker_TheLoadingWordWithItsReferenceLanes
import Definitions.Def_APFSeeker_ARowOfOffersOnOneOriginalService

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open Seeker.Guard374

open APFOne (InClass Respects)

open Astra.EmissionMultiplicity (source kept)

theorem full (j : Rd n) (p : RawBatch n) (T : Table) :
    valid (sweep T j p) ↔ T = target := by
  constructor
  · intro h
    have all : valid (tableTest T) := fun t ht => h t (List.mem_append_left _ ht)
    funext x y
    exact all (x,y,T x y) (by cases x <;> cases y <;> simp [tableTest])
  · rintro rfl
    have ck (a b : Outs n) : valid (checks target a b) := by
      intro z hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      rfl
    intro t ht
    rcases List.mem_append.mp ht with k|k
    · have init : valid (tableTest target) := by simp [valid,tableTest,target]
      exact init t k
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp k
      rcases List.mem_append.mp hi with h|h
      · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
        exact ck v (panel j i) t hv
      · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
        exact ck v (oneMatch j) t hv

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr in
theorem admissible (j : Rd n) (p : RawBatch n) (T : Table) :
    InClass B gTwo source ⟨_,trial (sweep T j p)⟩ ↔ T = target :=
  (bound B hc hr _).2.2.trans (full j p T)

include hC hd hc hr in
theorem exactRead (j : Rd n) (p : RawBatch n) (T : Table)
    (hp : InClass B gTwo source ⟨_,trial (sweep T j p)⟩) :
    report δ T j p = panelRead j (number δ C j p) := by
  obtain rfl := (admissible B hc hr j p T).mp hp
  have obs : ∀ a b, incidenceOf target a b = intensity (seat a) (seat b) := by
    intro a b
    rw [bit]
    cases a <;> cases b <;> simp [incidenceOf,target]
  rw [← answered δ C hC hd]
  funext i
  have h := (agrees (incidenceOf target) δ ofMarks C hC obs j [] (readList p)
    (testBatch j i)).2.2.2.trans
    (Find372.one ofMarks δ C hC j [] (readList p) (testBatch j i)).symm
  simpa only [report,askPanel,testBatch,Nat.mul_one] using h

end Seeker.Raw374
