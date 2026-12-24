/-
name: APFSeeker_What_can_follow_the_counting_wire_tells_two_families_of_the_example_apart_exactly_when_their_number_does_and_when_their_certified_readings_do
title: What can follow the counting wire tells two families of the example apart exactly when their number does, and when their certified readings do
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 readable, scaled, bridge, registeredFlight: with as many references.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AFamilyOfTwoMembersWithANumberOfReferences
import Theorems.Thm_APFSeeker_Two_pairs_of_members_with_one_mark_changed_over_have_the_same_total_and_the_one_wire_tells_them_apart_while_the_other_does_not
import Definitions.Def_APFSeeker_TheTwoPairsOfMembersOfTheExample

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

open Seeker.Delivery376

theorem readable (s : Data) (k : {l : ℕ // 0 < l}) :
    ∃ p : RawBatch 2, readList p = sheet s k := onto _

include hC hd in
theorem scaled (j : Rd 2) {p : RawBatch 2} {s : Data} {k : {l : ℕ // 0 < l}}
    (h : readList p = sheet s k) :
    number δ C j p = (k.val:ℝ)⁻¹ • together s := by
  rw [number,h,at_price ofMarks δ C hC hd]
  simp [sheet,famNum,together]

variable (B : NNReal) (hc : 1 ≤ B) (hr : APFOne.Respects B)

include hC hd hc hr in
theorem bridge (j : Rd 2) (s t : Data) (k : {l : ℕ // 0 < l}) (p q : RawBatch 2)
    (u : readList p = sheet s k) (v : readList q = sheet t k) :
    (profile B (flight false s) = profile B (flight false t) ↔ number δ C j p = number δ C j q) ∧
    (profile B (flight false s) = profile B (flight false t) ↔ certified δ B j p = certified δ B j q) := by
  rw [distinguishes δ C hC hd B hc hr, sumState B hc hr,
    scaled δ C hC hd j u,scaled δ C hC hd j v]
  have nn : (k.val : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.property.ne')
  simp only [(smul_right_injective _ nn).eq_iff,iff_self, and_self]

include hc hr in
theorem registeredFlight (d : Bool) (s : Data) :
    (⟨gTwo, APFOne.alignTwo B hr APFOne.TicksBeforePair.site⟩ ∈
      APFOne.actualJointTwo B hr APFOne.TicksBeforePair.site) ∧
    Seeker.Derivation.sameWord ∈ APFOne.Retarget.joints B hr gTwo
      (APFOne.alignTwo B hr APFOne.TicksBeforePair.site).carried ∧
    APFOne.InClass B gTwo Astra.EmissionMultiplicity.source Seeker.Derivation.sameWord.val ∧
    Seeker.Trial150.Complete B hr false (start s) (started s) ∧
    Seeker.Trial150.Complete B hr false (inbound s) (placed s) ∧
    Seeker.Trial150.Complete B hr false (flight d s) (delivered d s) := by
  have h := registered B hc hr
  exact ⟨h.1,h.2.1,h.2.2.2.2.1,(fromSource B hc hr s).1,firstHeld B hc hr s,carried B hc hr d s⟩

end Seeker.Raw376
