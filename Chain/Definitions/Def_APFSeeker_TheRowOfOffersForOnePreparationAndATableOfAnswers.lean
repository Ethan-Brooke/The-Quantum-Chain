/-
name: APFSeeker_TheRowOfOffersForOnePreparationAndATableOfAnswers
title: The row of offers for one preparation and a table of answers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Table, target, incidenceOf, checks, column, tableTest, sweep, report. With four controls in it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheLoadingWordWithItsReferenceLanes
import Definitions.Def_APFSeeker_ARowOfOffersOnOneOriginalService
import Theorems.Thm_APFSeeker_For_one_preparation_the_loading_word_the_width_and_the_room_reached_are_the_same_whichever_of_the_fixed_questions_is_asked_after_it
import Theorems.Thm_APFSeeker_A_row_of_such_offers_on_one_service_runs_exactly_when_every_answer_offered_is_right_and_leaves_the_full_room_and_every_paid_future_as_they_were_at_three_units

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

/-- All positive offers are specified by the proposed Boolean table.
    The physical cell is actually required to answer every occurrence. -/
abbrev Table := Bool → Bool → Bool

def target : Table := fun x y => decide (x = y)

def incidenceOf (T : Table) (x y : Bool) : ℝ := if T x y then 1 else 0

def checks (T : Table) (v u : Outs n) : List Check :=
  (Finset.univ : Finset (Rd n)).toList.map fun k => (v k,u k,T (v k) (u k))

def column (T : Table) (j : Rd n) (p : Batch n) (i : Rd n) : List Check :=
  (p.1.flatMap fun v => checks T v (panel j i)) ++
  (List.replicate p.2.val (high n)).flatMap fun v => checks T v (oneMatch j)

def tableTest (T : Table) : List Check :=
  [(false,false,T false false),(false,true,T false true),
   (true,false,T true false),(true,true,T true true)]

def sweep (T : Table) (j : Rd n) (p : RawBatch n) : List Check :=
  tableTest T ++ (Finset.univ : Finset (Rd n)).toList.flatMap (column T j (readList p))

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

def report (T : Table) (j : Rd n) (p : RawBatch n) (i : Rd n) :=
  scoreOf (incidenceOf T) δ j [] (readList p) (testBatch j i)

end Seeker.Raw374
