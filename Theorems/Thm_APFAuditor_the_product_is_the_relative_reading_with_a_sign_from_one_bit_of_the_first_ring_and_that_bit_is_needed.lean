/-
name: APFAuditor_the_product_is_the_relative_reading_with_a_sign_from_one_bit_of_the_first_ring_and_that_bit_is_needed
title: The product is the relative reading with a sign from one bit of the first ring, and that bit is needed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The common knock keeps the relative reading and changes whether the first ring's two marks differ.
 2. The product is the relative reading, turned over exactly when cells 3 and 7 of the first ring differ.
 3. Any one bit of the first ring that lets the product be told from the relative reading is that bit, or its opposite.
 4. No sum of answers of the first alone, of the second alone, and of answers the common knock leaves, is the product.
note: rawJoint names the product of two readings and is not the raw joint of row 557. Combinations that are not sums are outside statement 4. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheProductAndTheRelativeReadingOfTwoSettledRingsByTheirMarks
import Theorems.Thm_APFAuditor_the_four_readings_are_met_by_actual_held_families_and_the_mirrored_family_knocked_once_agrees_from_00_and_parts_from_10
import Definitions.Def_APFAuditor_HeldFamiliesOfAnyWholeNumberAndTheMirroredFamilyKnockedOnce

set_option autoImplicit false

namespace Auditor262

open Auditor259 APFOccupant.AnyRings APFPaper5.K1.SideAndRing

open APFBuilder.K1OnHeldRings (against)

open APFOne.TheFamilyOnTheRing

theorem advanceMark {r : St} (h : held r) :
    held (knock r) ∧ markPair (knock r) = turn (markPair r) := by
  obtain ⟨e,u,v⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ h
  exact ⟨e,Prod.ext u v⟩

theorem relFixed (p q : M) : rel (turn p) (turn q) = rel p q ∧
    differs (turn p) = !differs p := by
  revert p q
  decide

theorem relValue (p q : M) : relJoint p q = quarter * (star (phi p) * phi q) := by
  revert p q
  decide

theorem applyBit (p q : M) : rawJoint p q = sign (differs p) * relJoint p q := by
  revert p q
  decide

theorem onStates (r s : St) (h : held s) :
    let t := [fun _ : Fin 1 => r]
    let u := [fun _ : Fin 1 => s]
    reading (family false t u) 0 = rawJoint (markPair r) (markPair s) ∧
    reading (alternative t u) 0 = relJoint (markPair r) (markPair s) := by
  have hs : settled [fun _ : Fin 1 => s] := by
    intro c hc k
    simp only [List.mem_singleton] at hc
    subst c
    exact h
  intro t u
  have d := counted true t hs
  change reading (family false t u) 0 = _ ∧ reading ((family true t u).map knockCtx) 0 = _
  rw [(counted false t hs).2,step _ d.1,d.2,relValue]
  unfold t
  rw [marks,marks]
  exact ⟨rfl,rfl⟩

/-- All four relative results split. A decoder gets the relative pair
    and an additional yes/no supplied by the first ring alone. -/
theorem bitNeeded (f : M → Bool) (decode : M → Bool → G)
    (h : ∀ p q, decode (rel p q) (f p) = rawJoint p q) (p : M) :
    f p = xor (f (false,false)) (differs p) := by
  have sep (x y : M) (e : differs x ≠ differs y) : f x ≠ f y := by
    intro same
    have diag : ∀ a b : M, differs a ≠ differs b →
        rel a a = rel b b ∧ rawJoint a a ≠ rawJoint b b := by decide
    obtain ⟨hr,hn⟩ := diag x y e
    apply hn
    rw [← h,← h,hr,same]
  have left := sep (false,false) (true,false) (by decide)
  have right := sep (false,false) (false,true) (by decide)
  have top := sep (true,true) (false,true) (by decide)
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp only [differs] <;> revert left right top <;>
    generalize f (false,false) = w <;> generalize f (true,false) = x <;>
    generalize f (false,true) = y <;> generalize f (true,true) = z <;>
    revert w x y z <;> decide

theorem barrier (left right : M → G) (same : M → M → G)
    (inv : ∀ p q, same (turn p) (turn q) = same p q) :
    ¬ ∀ p q, rawJoint p q = left p + right q + same p q := by
  intro h
  have k (p q : M) : box rawJoint p q = box rawJoint (turn p) (turn q) := by
    unfold box
    simp only [h,inv]
    ring
  exact (by decide : box rawJoint (false,false) (true,false) ≠
    box rawJoint (turn (false,false)) (turn (true,false))) (k _ _)

theorem mixed :
    box rawJoint (false,false) (true,false) = 4 ∧
    box rawJoint (turn (false,false)) (turn (true,false)) = -4 := by decide

end Auditor262
