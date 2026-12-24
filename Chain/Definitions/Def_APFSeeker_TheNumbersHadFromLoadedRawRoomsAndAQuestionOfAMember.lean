/-
name: APFSeeker_TheNumbersHadFromLoadedRawRoomsAndAQuestionOfAMember
title: The numbers had from loaded raw rooms and a question of a member
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: available, jointQuestion. With the matching trial on the original service.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheSignedCountsOfAFamilyOnEachRing
import Theorems.Thm_APFSeeker_The_two_families_of_the_example_give_the_same_number_the_same_certified_readings_and_paid_futures_on_the_original_service_and_different_loaded_rooms_on_the_rebuilt
import Theorems.Thm_APFSeeker_With_as_many_references_the_number_of_a_family_gives_its_four_signed_counts_on_each_ring_and_is_given_by_them_and_the_certified_readings_tell_just_that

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

open APFOne (InClass Respects)

open Seeker.Guard374

open Astra.EmissionMultiplicity (source kept)

open APFOne.OccupiedFlight (charge)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

/-- Numbers recovered from a raw physical class, with a completed original
    three-address comparison experiment on the corresponding signs. -/
def available (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (r : Respects B) (j : Rd n) :
    Set (Fin n → ℂ) :=
  {z | ∃ p : RawBatch n,
    let L := experiment j p j
    let w := trial (sweep target j p)
    (∃ s : StM ofMarks (width L),
      Executes (stepM ofMarks) (lay (width L) (start L)) (seatM ofMarks (width L)) s ∧
      resource (width L) ⟨_,lay (width L) (start L)⟩ = ∅ ∧ raw δ C ofMarks h s ∧
      z = recover δ C h j p.2 L.length (physicalClass _ s)) ∧
    Executes APFOne.step w source kept ∧ InClass B gTwo source ⟨_,w⟩ ∧
    Seeker.Return.satisfies B r kept ∧ charge w = Seeker.Dispatch.keys ∧
    (charge w).card = 3 ∧ certified δ B j p = {panelRead j z} ∧
    ∀ {g : APFOne.Ctx} (u : Word APFOne.Fr gTwo g),
      InClass B gTwo source ⟨_,w.append u⟩ ↔ (∃ t, Executes APFOne.step u kept t) ∧
      ((Seeker.Dispatch.keys ∪ charge u).card:NNReal) ≤ cap B gTwo}

/-- The raw room itself is strictly finer than any family-only record in
    this experiment. The question is insensitive to both member orders. -/
def jointQuestion (p : RawBatch 2) :=
  (readList p).1.any (fun v => v (0,false) && v (0,true))

end Seeker.Raw375
