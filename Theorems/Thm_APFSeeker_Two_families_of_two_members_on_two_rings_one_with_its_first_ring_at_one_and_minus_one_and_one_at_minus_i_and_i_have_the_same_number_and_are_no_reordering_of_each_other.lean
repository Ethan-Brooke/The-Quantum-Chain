/-
name: APFSeeker_Two_families_of_two_members_on_two_rings_one_with_its_first_ring_at_one_and_minus_one_and_one_at_minus_i_and_i_have_the_same_number_and_are_no_reordering_of_each_other
title: Two families of two members on two rings, one with its first ring at one and minus one and one at minus i and i, have the same number and are no reordering of each other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 sum, joint, unrelated, scalar, unit: the example of the packet.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoFamiliesOfTwoMembersOnTwoRingsWithOneNumber
import Theorems.Thm_APFSeeker_The_raw_number_of_a_loaded_preparation_can_be_had_from_its_physical_class_alone_as_B01_has_it_before_any_question_is_chosen
import Definitions.Def_APFSeeker_ReadingTheRawNumberBackFromAPhysicalClass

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

theorem sum (c a : Bool) : famNum (pair c a).1 = (2:ℝ) • axis := by
  funext i
  simp only [pair,famNum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Pi.add_apply,Pi.zero_apply,Pi.smul_apply,phases,row,axis]
  by_cases h : i = 0
  · cases c <;> cases a <;> simp [h,ph]
  · simp [h,ph, two_smul]

theorem joint (c a : Bool) :
    (pair c a).1.any (fun v => v (0,false) && v (0,true)) = !c := by
  cases c <;> cases a <;> rfl

theorem unrelated (a b : Bool) :
    ¬ (pair false a).1.Perm (pair true b).1 := by
  intro h
  have h' := h.subset (show row false a ∈ (pair false a).1 from List.mem_cons_self)
  have out (t : Bool) : row false a ≠ row true t := by
    intro e
    have x := congrFun e (0,false)
    have y := congrFun e (0,true)
    cases a <;> cases t <;> contradiction
  simp [pair, out] at h'

include hC hd in
theorem scalar (j : Rd 2) {p : RawBatch 2} {c a : Bool} (h : readList p = pair c a) :
    number δ C j p = axis := by
  rw [number,h, at_price ofMarks δ C hC hd, sum, smul_smul]
  change (((2 : ℕ):ℝ)⁻¹ * 2) • axis = axis
  norm_num

theorem unit : state axis 1 = 1 := by
  change (star axis ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ axis)).re = 1
  simp [dotProduct,Fin.sum_univ_two,axis]

end Seeker.Raw375
