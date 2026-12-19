/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_every_listed_record_class_agrees_and_the_earlier_books_protect_only_their_own_readings
title: Every listed record class agrees and the earlier books protect only their own readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: The same actual task list gives the same recorded class for all the served cuts. The narrow history rule holds on the original native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_paid_output_questions_characterize_the_held_cuts_but_current_listed_records_still_fail
import Definitions.Def_APFB06_SentenceElevenReadNarrowOffTheHistory
import Definitions.Def_APFPaper5_K2_RecordedClass
import Theorems.Thm_APFOne_the_one_worlds_protocols_one_record_each_every_record_drawn_and_a_protocol_that_draws_nothing

set_option autoImplicit false

namespace Seeker.Record300
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

variable {C : NNReal} {n : Fin 4}

/-- The installed no-change statement, with its actual earlier history,
    follows on these process data without a profile-completeness law. -/
theorem history (C : NNReal) (hr : Respects C) :
    APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration (cap C)
      (Retarget.domain C hr) protocols keptFrag
      (fun g p s t => suff g p s (Retarget.tasks C hr g t)) := by
  intro g v w a x y _ empty ran t _
  exact a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
    g w x y empty ran _ (Retarget.tasks C hr g t).property

/-- What these keys record is fixed by the world's actual reading relation.
    A tag for a place need not carry the value of the gate being tested. -/
theorem recordedIff (C : NNReal) (hr : Respects C) (g : Ctx) (ks : Finset (Rec g))
    (t : APFB06.Task (InClass C g) (Retarget.domain C hr g)) :
    APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      (Retarget.domain C hr) protocols
      (fun h p s d => suff h p s (Retarget.tasks C hr h d)) g ks t ↔
    ∃ r ∈ ks, Reads g r (Retarget.tasks C hr g t).val := by
  constructor
  · rintro ⟨_,s,sub,r,hrs,rd⟩
    exact ⟨r,sub hrs,rd⟩
  · rintro ⟨r,hrs,rd⟩
    exact ⟨pNoneOne g,↑ks,Set.Subset.rfl,r,hrs,rd⟩

/-- Every finite selection from the actual physical task domain, and
    every common assignment of records to those families. -/
theorem sameRecords {W : Type*} (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (h : ready n) (u v : Script)
    (S : Finset (APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo)))
    (keeps : Finset (APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo)) → W → Bool) :
    let read := fun t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo) => t.val
    let x := APFB01.physicalClass (InClass C gTwo) (room n u)
    let y := APFB01.physicalClass (InClass C gTwo) (room n v)
    heldFamily read S x = heldFamily read S y ∧
      recordedClass keeps read S x = recordedClass keeps read S y := by
  intro read x y
  have same : heldFamily read S x = heldFamily read S y := by
    apply Finset.filter_congr
    intro d _
    have e : read d x = read d y :=
      congrFun (compareCuts hc hr b h u v).2 (Retarget.tasks C hr gTwo d)
    exact iff_of_eq (congrArg (fun a => a = true) e)
  exact ⟨same,congrArg (APFPaper5.K2.keptClass keeps) same⟩

/-- All executed words with no kept key preserve every one of the
    historical readings, even when the earlier word contains a test. -/
theorem afterPrior (C : NNReal) (hr : Respects C) {a x y : Room}
    (p w : LocalWord) (pr : Executes step p a x)
    (zero : charge w = ∅) (ran : Executes step w x y)
    (t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo))
    (kept : ∃ r ∈ charge p, Reads gTwo r (Retarget.tasks C hr gTwo t).val) :
    t.val (APFB01.physicalClass (InClass C gTwo) y) =
    t.val (APFB01.physicalClass (InClass C gTwo) x) :=
  history C hr gTwo p w a x y pr zero ran t ((recordedIff C hr gTwo (charge p) t).2 kept)

end Seeker.Record300
