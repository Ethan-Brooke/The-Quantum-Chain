/-
name: APFSeeker_With_both_signs_left_out_the_answers_that_ran_are_enough_to_give_every_reading_by_where_they_stand_in_the_row
title: With both signs left out the answers that ran are enough to give every reading, by where they stand in the row
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 onTape, oneRow, noSignInput, recoveredFromLabels: the order of the row is given.
note: P11 stays counted. The answers are not kept in the room at the end.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheAnswersThatRanWithBothSignsLeftOut
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies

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

/-- This is literally the list of the tested branches, dropping both sign inputs. -/
theorem onTape (T : Table) (j : Rd n) (p : Batch n) (i : Rd n) :
    (labels T j p i).1.flatten ++ (labels T j p i).2.flatten =
      (column T j p i).map (fun t => t.2.2) := by
  have aux (P : List (Outs n)) (u : Outs n) :
      (P.map (fun v => (checks T v u).map (fun t => t.2.2))).flatten =
      (P.flatMap fun v => checks T v u).map (fun t => t.2.2) := by
    induction P with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,ih]
  unfold labels column
  rw [List.map_append,aux,aux]

theorem oneRow (T : Table) (v u : Outs n) :
    sumBits δ ((checks T v u).map fun t => t.2.2) =
      Link371.measure (incidenceOf T) δ v [] u := by
  unfold sumBits checks Link371.measure
  simp only [List.map_map,Finset.sum_map_toList]
  rfl

theorem noSignInput (T : Table) (j : Rd n) (p : RawBatch n) (i : Rd n) :
    fromLabels δ n (labels T j (readList p) i) = report δ T j p i := by
  simp only [report,fromLabels,labels,List.map_map,Function.comp_def,oneRow,
    scoreOf,standard,testBatch,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hC hd hc hr in
theorem recoveredFromLabels (j : Rd n) (p : RawBatch n) (T : Table)
    (hp : InClass B gTwo source ⟨_,trial (sweep T j p)⟩) :
    (fun i => fromLabels δ n (labels T j (readList p) i)) = panelRead j (number δ C j p) := by
  rw [← exactRead δ C hC hd B hc hr j p T hp]
  exact funext (noSignInput δ T j p)

end Seeker.Raw374
