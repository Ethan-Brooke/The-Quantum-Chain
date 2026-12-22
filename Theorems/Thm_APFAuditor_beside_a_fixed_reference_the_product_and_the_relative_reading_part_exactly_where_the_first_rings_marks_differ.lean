/-
name: APFAuditor_beside_a_fixed_reference_the_product_and_the_relative_reading_part_exactly_where_the_first_rings_marks_differ
title: Beside a fixed reference, the product and the relative reading part exactly where the first ring's two marks differ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Two rings at 00, and the same two each knocked once, have the same relative reading, and products 2i and -2i.
 2. Beside the reference 2i the squared sizes are 16 and nought for the product, 16 and 16 for the relative reading.
 3. Beside 1 + 3i the tables are 26, 10, 10, 2 and 26, 10, 18, 26, all positive.
 4. If a later test tells the two preparations apart, something beyond the relative reading is still there to tell them.
note: Scores of numbers. No preparation, reference, price or registered outcome is shown, and a predicted nought is not a registered negative. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_SquaredSizesOfTwoReadingsBesideAFixedReference
import Theorems.Thm_APFAuditor_the_product_is_the_relative_reading_with_a_sign_from_one_bit_of_the_first_ring_and_that_bit_is_needed
import Definitions.Def_APFAuditor_TheProductAndTheRelativeReadingOfTwoSettledRingsByTheirMarks

set_option autoImplicit false

namespace Auditor263

open Auditor259 Auditor262

open APFPaper5.K1.SideAndRing (knock held)

theorem cuts :
    held base ∧ held (knock base) ∧ markPair base = u ∧ markPair (knock base) = v := by
  unfold held
  decide

theorem reference :
    settled (A ++ A ++ D) ∧ reading (A ++ A ++ D) 0 = ref := by
  obtain ⟨ha,hd,ea,ed⟩ := originalCuts
  refine ⟨Auditor262.join (Auditor262.join ha ha) hd,?_⟩
  rw [Auditor262.add,Auditor262.add,ea,ed]
  decide

theorem equalRelative :
    rel u u = rel v v ∧ rawJoint u u = ⟨0,2⟩ ∧ rawJoint v v = ⟨0,-2⟩ ∧
    relJoint u u = ⟨0,2⟩ ∧ relJoint v v = ⟨0,2⟩ := by decide

theorem tables :
    table (fun p q => weight (rawJoint p q)) = [4,4,4,4] ∧
    table (fun p q => weight (relJoint p q)) = [4,4,4,4] ∧
    table (fun p q => score (rawJoint p q)) = [26,10,10,2] ∧
    table (fun p q => score (relJoint p q)) = [26,10,18,26] := by decide

theorem calibratedAll (p q : M) :
    0 < score (rawJoint p q) ∧ 0 < score (relJoint p q) ∧
    (score (rawJoint p q) = score (relJoint p q) ↔ differs p = false) := by
  revert p q
  decide

theorem binaryContrast :
    weight (⟨0,2⟩ + rawJoint u u) = 16 ∧ weight (⟨0,2⟩ + rawJoint v v) = 0 ∧
    weight (⟨0,2⟩ + relJoint u u) = 16 ∧ weight (⟨0,2⟩ + relJoint v v) = 16 := by decide

/-- The extra argument stands for everything else still available
    to a fixed later test. The conclusion forces some difference,
    not a particular extra record or an independently paid address. -/
theorem later {X Y : Type*} (rest : M → M → X) (offer : M → X → Y)
    (h : offer (rel u u) (rest u u) ≠ offer (rel v v) (rest v v)) :
    rest u u ≠ rest v v := by
  intro he
  apply h
  rw [equalRelative.1,he]

end Auditor263
