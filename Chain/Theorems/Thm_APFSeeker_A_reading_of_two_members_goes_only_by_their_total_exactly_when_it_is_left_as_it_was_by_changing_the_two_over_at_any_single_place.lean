/-
name: APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_single_place
title: A reading of two members goes only by their total exactly when it is left as it was by changing the two over at any single place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 oneAtATime.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtOnePlace
import Theorems.Thm_APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_places_one_likes
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtSomePlacesAndNotAtOthers

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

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

theorem oneAtATime {A : Type*} (F : Outs n × Outs n → A) :
    (∀ p q, together p = together q → F p = F q) ↔
    (∀ j p, F (one j p) = F p) := by
  rw [criterion]
  constructor
  · exact fun h _ p => h _ p
  intro h f p
  have all (s : Finset (Fin n × Bool)) :
      F (switch (fun i => decide (i ∈ s)) p) = F p := by
    induction s using Finset.induction_on with
    | empty =>
      have id : switch (fun i => decide (i ∈ (∅ : Finset (Fin n × Bool)))) p = p := by
        apply Prod.ext <;> funext i <;> simp [switch]
      rw [id]
    | @insert j s hj ih =>
      have e : switch (fun i => decide (i ∈ insert j s)) p =
          one j (switch (fun i => decide (i ∈ s)) p) := by
        apply Prod.ext <;> funext i <;> by_cases eq : i = j
        all_goals simp [one,switch,eq,hj]
      rw [e,h,ih]
  have ef : (fun i => decide (i ∈ Finset.univ.filter (fun j => f j = true))) = f := by
    funext i
    simp
  rw [← ef]
  exact all _

end Seeker.Raw376
