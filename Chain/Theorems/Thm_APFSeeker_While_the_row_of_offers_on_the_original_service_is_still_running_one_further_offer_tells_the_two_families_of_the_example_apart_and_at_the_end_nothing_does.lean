/-
name: APFSeeker_While_the_row_of_offers_on_the_original_service_is_still_running_one_further_offer_tells_the_two_families_of_the_example_apart_and_at_the_end_nothing_does
title: While the row of offers on the original service is still running one further offer tells the two families of the example apart, and at the end nothing does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 appendSession, occurs, inFlight: the same suffix at the same place in the two rows.
note: P11 stays counted. The order of the row is given. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
import Definitions.Def_APFSeeker_TwoFamiliesOfTwoMembersOnTwoRingsWithOneNumber
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw375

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

open Seeker.Guard374

open APFOne (InClass Respects)

open Astra.EmissionMultiplicity (source kept)

open APFOne.OccupiedFlight (charge)

open Astra.HeldPortGate (held)

theorem appendSession (l k : List Check) :
    session (l ++ k) = (session l).append (session k) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨x,y,b⟩ := t
    simp only [List.cons_append,session,ih,Word.append_assoc]

theorem occurs {p : RawBatch 2} {c a : Bool} (hp : readList p = pair c a) :
    (xor a c, true, xor a c) ∈ sweep target anchor p := by
  unfold sweep
  rw [hp]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨anchor,by simp,?_⟩
  unfold column
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨row c a,List.mem_cons_self,?_⟩
  apply List.mem_map.mpr
  refine ⟨(0,true),by simp,?_⟩
  cases a <;> cases c <;> decide

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr in
theorem inFlight {p : RawBatch 2} {c a : Bool} (hp : readList p = pair c a) :
    let x := xor a c
    ∃ l r : List Check,
      let w := (trial l).append (launch x)
      trial (sweep target anchor p) =
        (w.append (Guard374.finish true x)).append (session r) ∧
      Executes APFOne.step (trial l) source kept ∧ Seeker.Return.satisfies B hr kept ∧
      Executes APFOne.step w source (held x false) ∧ InClass B gTwo source ⟨_,w⟩ ∧
      charge w = Seeker.Dispatch.keys ∧
      (InClass B gTwo source ⟨_,w.append (Guard374.finish true true)⟩ ↔ x = true) := by
  intro x
  obtain ⟨l,r,e⟩ := List.append_of_mem (occurs hp)
  have v := (Raw374.full anchor p target).mpr rfl
  rw [e] at v
  have ok : valid l := fun t h => v t (List.mem_append_left _ h)
  obtain ⟨go,yes,fee,next⟩ := live B hc hr l ok x
  have orig := intact B hc hr l ok
  refine ⟨l,r,?_,orig.1,orig.2.2.1,go,yes,fee,?_⟩
  · rw [e]
    simp only [trial, appendSession,session,Word.append_assoc,x]
  · exact (next true true).trans (by cases x <;> decide)

end Seeker.Raw375
