/-
name: APFSeeker_For_one_preparation_the_loading_word_the_width_and_the_room_reached_are_the_same_whichever_of_the_fixed_questions_is_asked_after_it
title: For one preparation the loading word, the width and the room reached are the same whichever of the fixed questions is asked after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 layoutEq, sameLoad, splitLoad, fromOneSeat, ports: the question comes after the load.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheLoadingWordWithItsReferenceLanes
import Theorems.Thm_APFSeeker_A_fixed_list_of_twice_n_questions_tells_every_vector_from_every_other_and_the_finite_preparations_come_as_near_as_asked_to_each
import Definitions.Def_APFSeeker_TheFixedListOfQuestionsAndItsAnswers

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

theorem layoutEq (L K : Members n) (h : L.map Prod.snd = K.map Prod.snd) :
    layout L = layout K := by
  induction L generalizing K with
  | nil => cases K with
    | nil => rfl
    | cons b K => simp at h
  | cons a L ih =>
    cases K with
    | nil => simp at h
    | cons b K =>
      simp only [List.map_cons,List.cons.injEq] at h
      let prepend (v : Outs n) (q : Σ g : ℕ, Outs g) : Σ g : ℕ, Outs g :=
        ⟨n+q.1, beside v q.2⟩
      exact congrArg₂ prepend h.1 (ih K h.2)

/-- In particular, the index of the question is not in the preparation. -/
theorem sameLoad (j : Rd n) (p : RawBatch n) (i : Rd n) :
    entry (experiment j p i) = entry (experiment j p j) := by
  have h : layout (experiment j p i) = layout (experiment j p j) := by
    apply layoutEq
    simp [experiment,group,Find372.signal,reference,testBatch,membersOf,Function.comp_def]
  exact congrArg (fun q : Σ g : ℕ, Outs g => (⟨q.1,lay q.1 q.2⟩ : Σ g : ℕ, Word Fr g g)) h

theorem splitLoad (L : Members n) :
    merged L = (lay (width L) (start L)).append (laterTest L) := by rfl

include hC in
theorem fromOneSeat (j : Rd n) (p : RawBatch n) (i : Rd n) :
    let L := experiment j p i
    let g := width L
    let u := lay g (start L)
    entry L = entry (experiment j p j) ∧
    (∃ a b : StM ofMarks g,
      Executes (stepM ofMarks) u (seatM ofMarks g) a ∧
      (∀ a', Executes (stepM ofMarks) u (seatM ofMarks g) a' → a' = a) ∧
      Executes (stepM ofMarks) (laterTest L) a b ∧ b.2 = marked (finish L)) ∧
    CtM ofMarks δ C g (seatM ofMarks g) ⟨_,u.append (laterTest L)⟩ ∧
    calibration δ g (resource g ⟨_,u.append (laterTest L)⟩) =
      δ * (marked (finish L)).card ∧
    (∀ k, CtM ofMarks δ C g (seatM ofMarks g)
      ⟨_,(u.append (laterTest L)).append (.single (.draw k))⟩ ↔ finish L k = true) := by
  intro L g u
  obtain ⟨b,go,_,book⟩ := completed ofMarks L
  rw [splitLoad] at go
  obtain ⟨a,first,tail⟩ := (executes_append _ _ _ _ _).mp go
  have hp := fromSeatPaid ofMarks δ C hC L
  exact ⟨sameLoad j p i,⟨a,b,first,fun _ h => uniqueEnd u h first,tail,book⟩,
    hp.1,wholeBill δ L,hp.2.1⟩

include hC in
theorem ports (B : NNReal) (ok : 5 ≤ cap B gTwo) (j : Rd n) (p : RawBatch n) (i : Rd n) :
    askPanel δ j p i = scoreOf (pulse B) δ j [] (readList p) (testBatch j i) := by
  have a := (Find372.paid ofMarks δ C hC B ok j [] (readList p) (testBatch j i)).2.2
  simpa only [askPanel,testBatch,Nat.mul_one] using a

end Seeker.Raw374
