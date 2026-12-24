/-
name: APFSeeker_With_as_many_references_the_number_of_a_family_gives_its_four_signed_counts_on_each_ring_and_is_given_by_them_and_the_certified_readings_tell_just_that
title: With as many references the number of a family gives its four signed counts on each ring and is given by them, and the certified readings tell just that
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 signs, totals, exactNet, observable, allThrough: so a question that goes by the counts alone can tell no more.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheSignedCountsOfAFamilyOnEachRing
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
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

open APFBuilder.K1Families APFOriented APFOccupant.AnyRings

theorem signs (p : RawBatch n) (r : Fin n) :
    famNum (readList p).1 r =
      (net p (r,false,false) : ℂ) + (net p (r,true,false) : ℂ)*Complex.I := by
  simpa only [famNum,readList,List.map_map,Function.comp_def,net] using
    number_of_family readRaw p.1 r

theorem totals (p q : RawBatch n) :
    famNum (readList p).1 = famNum (readList q).1 ↔ net p = net q := by
  constructor
  · intro h
    funext v
    obtain ⟨r,a,b⟩ := v
    have e := congrFun h r
    rw [signs,signs] at e
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    simp [Complex.mul_re,Complex.mul_im] at re im
    cases a <;> cases b
    · exact re
    · simpa [net,omult,oppN] using congrArg Neg.neg im
    · exact im
    · simpa [net,omult,oppN] using congrArg Neg.neg re
  · intro e
    funext r
    rw [signs,signs,e]

include hC hd in
theorem exactNet (j : Rd n) (p q : RawBatch n) (k : p.2 = q.2) :
    number δ C j p = number δ C j q ↔ net p = net q := by
  rw [number,number,at_price ofMarks δ C hC hd,at_price ofMarks δ C hC hd,← totals]
  change (p.2.val : ℝ)⁻¹ • _ = (q.2.val : ℝ)⁻¹ • _ ↔ _
  rw [k]
  have nn : (q.2.val : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr q.2.property.ne')
  exact (smul_right_injective _ nn).eq_iff

variable (B : NNReal) (hc : 1 ≤ B) (hr : APFOne.Respects B)

include hC hd hc hr in
theorem observable (j : Rd n) (p q : RawBatch n) (k : p.2 = q.2) :
    certified δ B j p = certified δ B j q ↔ net p = net q :=
  (distinguishes δ C hC hd B hc hr j p q).trans (exactNet δ C hC hd j p q k)

include hC hd hc hr in
theorem allThrough (j : Rd n) {Q A : Type*} (read : Q → RawBatch n → A)
    (uses : ∀ i p q, p.2 = q.2 → net p = net q → read i p = read i q)
    (p q : RawBatch n) (k : p.2 = q.2) :
    (certified δ B j p = certified δ B j q ∧ ∀ i, read i p = read i q) ↔
    number δ C j p = number δ C j q := by
  rw [distinguishes δ C hC hd B hc hr]
  exact ⟨And.left,fun e => ⟨e,fun i => uses i p q k ((exactNet δ C hC hd j p q k).mp e)⟩⟩

end Seeker.Raw375
