/-
name: APFSeeker_The_raw_number_of_a_loaded_preparation_can_be_had_from_its_physical_class_alone_as_B01_has_it_before_any_question_is_chosen
title: The raw number of a loaded preparation can be had from its physical class alone as B01 has it, before any question is chosen
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 unpack, preparation, atObject: from the class, the width and the size of the reference.
note: P11 stays counted. The class can hold more than the number. That the number is what the occupant carries is not shown.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ReadingTheRawNumberBackFromAPhysicalClass
import Theorems.Thm_APFSeeker_For_one_preparation_the_loading_word_the_width_and_the_room_reached_are_the_same_whichever_of_the_fixed_questions_is_asked_after_it
import Definitions.Def_APFSeeker_TheLoadingWordWithItsReferenceLanes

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

open APFB01 (PhysicalState physicalClass)

open Astra.OriginalMergeScope (blocks)

theorem unpack (L : Members n) : blocks n L.length (start L) = L.map Prod.snd := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simpa [blocks, start, beside] using congrArg (List.cons a.2) ih

theorem preparation (L : Members n) :
    ∃ a : StM ofMarks (width L),
      Executes (stepM ofMarks) (lay (width L) (start L)) (seatM ofMarks (width L)) a ∧
      a.2 = ∅ ∧ readAgainst (ofMarks.outs (width L) a.1) = start L := by
  obtain ⟨u,b,r,go⟩ := holds_run ofMarks [fromSeat (start L)] (seatM ofMarks (width L)) rfl
  refine ⟨u,go (.nil _) u rfl,b,?_⟩
  rw [r,show readAgainst (ofMarks.outs (width L) (seatM ofMarks (width L)).1) =
    fun _ => true from funext (seatM_reads ofMarks (width L))]
  exact every_reading_is_reached_from_the_seat _

include hC in
theorem atObject (j : Rd n) (p : RawBatch n) (i : Rd n) :
    let L := experiment j p i
    ∀ a : StM ofMarks (width L),
      Executes (stepM ofMarks) (lay (width L) (start L)) (seatM ofMarks (width L)) a →
      recover δ C hC j p.2 L.length (physicalClass (CtM ofMarks δ C (width L)) a) =
        number δ C j p := by
  intro L a go
  obtain ⟨b,run,_,r⟩ := preparation L
  have ab := uniqueEnd _ go run
  have names : L.map Prod.snd = (readList p).1 ++ List.replicate p.2.val (high n) := by
    simp [L,experiment,group,Find372.signal,reference,testBatch,membersOf,Function.comp_def,readList]
    change List.map Prod.snd
      (List.flatMap (fun o => List.replicate p.2.val (holdsOf [] ++ ordinary o, high n))
        [oneMatch j]) = _
    simp
  have sz := congrArg List.length names
  simp only [List.length_map,List.length_append,List.length_replicate] at sz
  have read : listed δ C hC (width L) (physicalClass (CtM ofMarks δ C (width L)) a) = start L := by
    rw [ab]; exact r
  have take : L.length - p.2.val = (readList p).1.length := by
    simpa using congrArg (fun k => k-p.2.val) sz
  unfold recover
  rw [read,unpack,names,take,List.take_left]
  rfl

end Seeker.Raw374
