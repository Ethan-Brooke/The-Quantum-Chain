/-
name: APFBuilder_AQuestionThatMayBeAskedAndWhatCanFollowAFamilyOfReadingsAndThePlaceARunOfHopsReachesOnSuchQuestions
title: A question that may be asked and what can follow a family of readings and the place a run of hops reaches on such questions
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, call 7's three ends on the questions that may be asked (Closet builder/662), 23 December 2026, after Auditor 309. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: MayBeAsked, follows, objectOf, placeOf, hopOn. After Auditor 309.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatCanFollowAFamilyOfReadingsAndARecordOfItAndTheMarksThatARunOfHopsLeavesOnHeldRingsAndThePlaceItReaches
import Theorems.Thm_APFBuilder_With_an_object_what_can_follow_it_objects_no_record_tells_apart_are_one_families_of_one_number_are_one_and_the_places_runs_of_hops_reach_on_held_rings_are_the_grid

set_option autoImplicit false

namespace APFBuilder.Derived662

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ}

/-- a question that may be asked: after a merged run, some runs, against a reference that is not empty and has at least as many -/
def MayBeAsked (n : ℕ) : Type := {x : Later n // 1 ≤ x.2.1 ∧ x.2.2.length ≤ x.2.1}

/-- **What can follow a family of readings,** on the questions that may be asked: what each is paid. By B01 this is the object. -/
noncomputable def follows (e : ℝ) (T : Outs n → List (Hold n)) (P : List (Outs n)) : MayBeAsked n → ℝ := fun x => whatFollows e T P x.1

/-- the object of a family of contexts at a place -/
noncomputable def objectOf (e : ℝ) (T : Outs n → List (Hold n)) (F : SetFamily n) : MayBeAsked n → ℝ := follows e T (together F)

variable {d : ℕ}

/-- the place a run of hops reaches: what can follow the marks it leaves, on the questions that may be asked -/
noncomputable def placeOf (e : ℝ) (T : Outs (d + 1) → List (Hold (d + 1))) (w : List (Fin d × Bool)) : MayBeAsked (d + 1) → ℝ := follows e T (marksOf w)

/-- a hop, as it acts on places -/
noncomputable def hopOn (e : ℝ) (T : Outs (d + 1) → List (Hold (d + 1))) (h : Fin d × Bool) (p : MayBeAsked (d + 1) → ℝ) : MayBeAsked (d + 1) → ℝ := by
  classical exact if q : ∃ w, placeOf e T w = p then placeOf e T (h :: q.choose) else p

end APFBuilder.Derived662
