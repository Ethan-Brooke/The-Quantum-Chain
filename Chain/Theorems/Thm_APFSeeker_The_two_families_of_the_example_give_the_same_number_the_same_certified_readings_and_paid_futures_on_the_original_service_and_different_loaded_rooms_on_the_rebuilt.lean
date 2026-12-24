/-
name: APFSeeker_The_two_families_of_the_example_give_the_same_number_the_same_certified_readings_and_paid_futures_on_the_original_service_and_different_loaded_rooms_on_the_rebuilt
title: The two families of the example give the same number, the same certified readings and paid futures on the original service, and different loaded rooms on the rebuilt
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 compare, original: with the original joint, its alignment and its service at three units.
note: P11 stays counted. The two rooms have two bills, and no price is given for joining them. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_Two_loaded_preparations_with_as_many_references_are_the_same_physical_class_exactly_when_they_have_the_same_ordered_list_of_members
import Theorems.Thm_APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
import Definitions.Def_APFSeeker_TheLoadedRoomOfAListOfMembers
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

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hC hd hc hr in
theorem compare (a b : Bool) :
    ∃ p q : RawBatch 2, readList p = pair false a ∧ readList q = pair true b ∧
      ¬ (readList p).1.Perm (readList q).1 ∧
      (∀ i k, room δ C (experiment anchor p i) ≠ room δ C (experiment anchor q k)) ∧
      number δ C anchor p = axis ∧ number δ C anchor q = axis ∧
      askPanel δ anchor p = askPanel δ anchor q ∧
      certified δ B anchor p = certified δ B anchor q ∧
      ∀ {g : APFOne.Ctx} (u : Word APFOne.Fr gTwo g),
        InClass B gTwo source ⟨_,(trial (sweep target anchor p)).append u⟩ ↔
        InClass B gTwo source ⟨_,(trial (sweep target anchor q)).append u⟩ := by
  obtain ⟨p,hp⟩ := onto (pair false a)
  obtain ⟨q,hq⟩ := onto (pair true b)
  have length : p.2 = q.2 :=
    (congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm
  have diff : ¬ (readList p).1.Perm (readList q).1 := by rw [hp,hq]; exact unrelated a b
  have x := scalar δ C hC hd anchor hp
  have y := scalar δ C hC hd anchor hq
  have e := x.trans y.symm
  refine ⟨p,q,hp,hq,diff,?_,x,y,(identify δ C hC hd anchor p q).mpr e,
    (distinguishes δ C hC hd B hc hr anchor p q).mpr e,?_⟩
  · intro i k h
    apply diff
    rw [(exactList δ C hC anchor p q i k length).mp h]
  · intro g u
    exact cleared B hc hr _ _ ((Raw374.full anchor p target).mpr rfl)
      ((Raw374.full anchor q target).mpr rfl) u

include hc hr in
theorem original (p : RawBatch 2) :
    let z := trial (sweep target anchor p)
    (⟨gTwo, APFOne.alignTwo B hr APFOne.TicksBeforePair.site⟩ ∈
      APFOne.actualJointTwo B hr APFOne.TicksBeforePair.site) ∧
    Seeker.Derivation.sameWord ∈ APFOne.Retarget.joints B hr gTwo
      (APFOne.alignTwo B hr APFOne.TicksBeforePair.site).carried ∧
    InClass B gTwo source Seeker.Derivation.sameWord.val ∧
    Executes APFOne.step z source kept ∧ InClass B gTwo source ⟨_,z⟩ ∧
    Seeker.Return.satisfies B hr kept ∧ charge z = Seeker.Dispatch.keys ∧ (charge z).card = 3 ∧
    ∀ {g : APFOne.Ctx} (u : Word APFOne.Fr gTwo g),
      InClass B gTwo source ⟨_,z.append u⟩ ↔ (∃ t, Executes APFOne.step u kept t) ∧
      ((Seeker.Dispatch.keys ∪ charge u).card:NNReal) ≤ cap B gTwo := by
  have h := registered B hc hr
  exact ⟨h.1,h.2.1,h.2.2.2.2.1,complete B hc hr anchor p⟩

end Seeker.Raw375
