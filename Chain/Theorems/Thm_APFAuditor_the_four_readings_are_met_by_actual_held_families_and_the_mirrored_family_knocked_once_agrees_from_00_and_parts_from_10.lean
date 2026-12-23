/-
name: APFAuditor_the_four_readings_are_met_by_actual_held_families_and_the_mirrored_family_knocked_once_agrees_from_00_and_parts_from_10
title: The four readings are met by actual held families, and the mirrored family knocked once agrees from 00 and parts from 10
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every whole Gaussian number times that of a ring at 00 is the number of a held family.
 2. So the four readings can be put on actual held families, with one link of unequal amounts.
 3. The mirrored family knocked once agrees with the product family whenever the first is at 00, and has the same length.
 4. With the first at 10 and the second at 00 they part: -2 and 2.
note: That a list exists says nothing of its preparation, and equal length says nothing of equal bills. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_HeldFamiliesOfAnyWholeNumberAndTheMirroredFamilyKnockedOnce
import Theorems.Thm_APFAuditor_a_family_counted_by_a_held_rings_two_marks_one_knock_apart_has_the_product_as_its_number_and_three_knocks_apart_the_mirrored_product
import Theorems.Thm_APFAuditor_for_a_law_adding_in_each_slot_four_readings_with_one_link_of_unequal_amounts_settle_that_it_is_the_product
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing
import Definitions.Def_APFAuditor_FourReadingsThroughOneLinkOfUnequalAmounts

set_option autoImplicit false

namespace Auditor262

open Auditor259 APFOccupant.AnyRings

theorem copyLaw {s : FamilyN 1} (hs : settled s) (n : ℕ) :
    settled (copies s n) ∧ reading (copies s n) 0 = (n : G) * reading s 0 := by
  induction n with
  | zero =>
    constructor
    · intro c hc; cases hc
    · simp [copies, reading,tallyN,numN_zero]
  | succ n ih =>
    refine ⟨join hs ih.1, ?_⟩
    rw [copies,add,ih.2,Nat.cast_succ]
    ring

theorem timesLaw {s : FamilyN 1} (hs : settled s) (n : ℤ) :
    settled (times s n) ∧ reading (times s n) 0 = (n : G) * reading s 0 := by
  cases n with
  | ofNat n => simpa [times] using copyLaw hs n
  | negSucc n =>
    obtain ⟨h,e⟩ := copyLaw hs (n+1)
    obtain ⟨k,f⟩ := signedArm true h
    refine ⟨k,?_⟩
    rw [times,f,e]
    simp [sign,Int.cast_negSucc]
    ring

theorem actualReadings (z : G) :
    settled A ∧ reading A 0 = seed ∧ settled (image z) ∧ reading (image z) 0 = z * seed := by
  obtain ⟨ha,hd,ea,ed⟩ := originalCuts
  obtain ⟨hc,ec⟩ := timesLaw ha z.re
  obtain ⟨hi,ei⟩ := timesLaw hd z.im
  refine ⟨ha,ea,join hc hi,?_⟩
  rw [image,add,ec,ei,ea,ed]
  apply Zsqrtd.ext <;> simp [seed]

/-- Compare four P5 families with any candidate additive in each slot.
    The comparisons involve only one P7 link and a settled 00.
    No correspondence between the two histories is presumed. -/
theorem fourFamilies (t : WayN 1 → ℤ) (h : unequal t) (B : Pair) :
    (∀ u ∈ [A, image (numN t 0)], ∀ v ∈ [A, image (numN t 0)],
      B (reading u 0) (reading v 0) = reading (family false u v) 0) ↔
    ∀ x y, B x y = x*y := by
  obtain ⟨ha,ea,hd,ed⟩ := actualReadings (numN t 0)
  have ok (v : FamilyN 1) (hv : v ∈ [A,image (numN t 0)]) : settled v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> assumption
  constructor
  · intro e x y
    have hit (u v : FamilyN 1) (hu : u ∈ [A,image (numN t 0)])
        (hv : v ∈ [A,image (numN t 0)]) :
        B (reading u 0) (reading v 0) = reading u 0 * reading v 0 :=
      (e u hu v hv).trans (counted false u (ok v hv)).2
    have p := hit A A (by simp) (by simp)
    have q := hit (image (numN t 0)) A (by simp) (by simp)
    have r := hit A (image (numN t 0)) (by simp) (by simp)
    have w := hit (image (numN t 0)) (image (numN t 0)) (by simp) (by simp)
    simp only [ea,ed] at p q r w
    exact four _ (usable t h) B (AddMonoidHom.mul : Pair) p q r w x y
  · intro e u _ v hv
    rw [e]
    exact (counted false u (ok v hv)).2.symm

/-- The late construction with one common knock passes every
    calibration with A in the first slot, at the same family size. -/
theorem anchor {s : FamilyN 1} (hs : settled s) :
    settled (alternative A s) ∧ (alternative A s).length = (family false A s).length ∧
    reading (alternative A s) 0 = reading (family false A s) 0 := by
  obtain ⟨h,e⟩ := counted true A hs
  refine ⟨fixed h, ?_, ?_⟩
  · simp [alternative,advance,size]
  · change reading ((family true A s).map knockCtx) 0 = _
    rw [step _ h,e,(counted false A hs).2,← mul_assoc,originalCuts.2.2.1]
    exact congrArg (fun z : G => z * reading s 0)
      (show quarter * view true ⟨1,1⟩ = view false ⟨1,1⟩ by decide)

theorem separate :
    settled (alternative D A) ∧ settled (family false D A) ∧
    reading (family false A A) 0 = ⟨0,2⟩ ∧ reading (alternative A A) 0 = ⟨0,2⟩ ∧
    reading (family false D A) 0 = -2 ∧ reading (alternative D A) 0 = 2 := by
  obtain ⟨ha,_,ea,ed⟩ := originalCuts
  have hd := counted true D ha
  refine ⟨fixed hd.1,(counted false D ha).1,?_⟩
  rw [(anchor ha).2.2,(counted false A ha).2,(counted false D ha).2,
      show reading (alternative D A) 0 = _ from step _ hd.1 0,hd.2,ea,ed]
  decide

end Auditor262
