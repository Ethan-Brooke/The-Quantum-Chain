/-
name: APFSeeker_The_numbers_had_from_loaded_raw_rooms_come_as_near_as_asked_to_every_vector_and_a_room_still_tells_more_than_the_number_of_its_family
title: The numbers had from loaded raw rooms come as near as asked to every vector, and a room still tells more than the number of its family
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 wholeRange, fills, uniqueExtension, outside, boundary: two continuous readings that agree there agree everywhere.
note: P11 stays counted. That the carrier of the count is the number and not the room is not shown. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheNumbersHadFromLoadedRawRoomsAndAQuestionOfAMember
import Theorems.Thm_APFSeeker_The_two_families_of_the_example_give_the_same_number_the_same_certified_readings_and_paid_futures_on_the_original_service_and_different_loaded_rooms_on_the_rebuilt
import Theorems.Thm_APFSeeker_With_as_many_references_the_number_of_a_family_gives_its_four_signed_counts_on_each_ring_and_is_given_by_them_and_the_certified_readings_tell_just_that
import Definitions.Def_APFSeeker_TheSignedCountsOfAFamilyOnEachRing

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

include hc hd in
theorem wholeRange (j : Rd n) :
    available δ C B hC hr j = Set.range (number δ C j) := by
  ext z
  constructor
  · rintro ⟨p,⟨s,run,_,_,eq⟩,_⟩
    exact ⟨p, (atObject δ C hC j p j s run).symm.trans eq.symm⟩
  · rintro ⟨p,rfl⟩
    have a := placed δ C hC (experiment j p j)
    obtain ⟨go,paid,task,fee,card,next⟩ := complete B hc hr j p
    exact ⟨p,⟨_,a.1,rfl,a.2.1,(atObject δ C hC j p j _ a.1).symm⟩,
      go,paid,task,fee,card,certificate δ C hC hd B hc hr j p,next⟩

include hc hd in
theorem fills (j : Rd n) :
    closure (available δ C B hC hr j) = Set.univ := by
  rw [wholeRange δ C hC hd B hc hr]
  exact (Raw374.dense δ C hC hd j).closure_eq

include hc hd in
theorem uniqueExtension (j : Rd n) {A : Type*} [TopologicalSpace A] [T2Space A]
    (f g : (Fin n → ℂ) → A) (cf : Continuous f) (cg : Continuous g)
    (h : ∀ z ∈ available δ C B hC hr j, f z = g z) : f = g := by
  have incl : closure (available δ C B hC hr j) ⊆ {z | f z = g z} :=
    closure_minimal (fun z hz => h z hz) (isClosed_eq cf cg)
  rw [fills δ C hC hd B hc hr j] at incl
  exact funext fun z => incl (Set.mem_univ z)

theorem outside : axis ∉ Set.range (@phases 2) := by
  rintro ⟨v,e⟩
  have atZero := congrFun e 0
  simp only [phases,axis] at atZero
  cases h : v (0,false) <;> cases k : v (0,true) <;> simp [h,k,ph] at atZero

include hc hd hr hC in
theorem boundary (a b : Bool) :
    ∃ p q : RawBatch 2, readList p = pair false a ∧ readList q = pair true b ∧
      p.2 = q.2 ∧ net p = net q ∧ certified δ B anchor p = certified δ B anchor q ∧
      jointQuestion p ≠ jointQuestion q ∧
      room δ C (experiment anchor p anchor) ≠ room δ C (experiment anchor q anchor) := by
  obtain ⟨p,q,hp,hq,_,rooms,_,_,_,e,_⟩ := Raw375.compare δ C hC hd B hc hr a b
  have k : p.2 = q.2 := (congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm
  refine ⟨p,q,hp,hq,k,(observable δ C hC hd B hc hr anchor p q k).mp e,e,?_,rooms _ _⟩
  unfold jointQuestion
  rw [hp,hq,joint,joint]
  decide

end Seeker.Raw375
