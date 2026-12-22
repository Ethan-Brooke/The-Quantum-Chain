/-
name: APFSib_of_the_two_families_made_from_two_marks_the_mirrored_one_compares_the_two_at_the_same_moment_and_the_product_carries_what_crossed_one_knock_on
title: Of the two families made from two marks, the mirrored one compares the two at the same moment, and the product carries what crossed one knock on
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet acab7f48d, e398d79ef and 6f220effb (MSG Sib 651 to 653), 21 December 2026; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Four knocks bring a held family's number home.
 2. The mirrored family: what the first shows now goes with the second now, and what the first showed a knock ago goes
    with the second as it was a knock ago.
 3. The product family: what the first shows now goes with the state offered, and what the first showed a knock ago goes
    with that same state knocked once since.
note: It names what each family does with the earlier moment. It does not say which one the world takes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_a_family_counted_by_a_held_rings_two_marks_one_knock_apart_has_the_product_as_its_number_and_three_knocks_apart_the_mirrored_product
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing

set_option autoImplicit false

namespace APFSib.Moments

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

/-- Four knocks bring a held family home, in number. -/
theorem four_home {s : FamilyN 1} (h : settled s) :
    reading (advance (advance (advance (advance s)))) 0 = reading s 0 := by
  have e1 := step s h 0
  have e2 := step _ (fixed h) 0
  have e3 := step _ (fixed (fixed h)) 0
  have e4 := step _ (fixed (fixed (fixed h))) 0
  change reading ((advance (advance (advance s))).map knockCtx) 0 = _
  rw [e4]
  change quarter * reading ((advance (advance s)).map knockCtx) 0 = _
  rw [e3]
  change quarter * (quarter * reading ((advance s).map knockCtx) 0) = _
  rw [e2]
  change quarter * (quarter * (quarter * reading (s.map knockCtx) 0)) = _
  rw [e1]
  have q : quarter * quarter = -1 := by decide
  linear_combination (reading s 0) * (quarter * quarter - 1) * q

/-- **The opposite family compares the two at the same moment, twice.** What the first showed now goes with the second now,
and what the first showed a knock ago goes with the second as it was a knock ago. -/
theorem opposite_is_the_same_moment (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) :
    reading (offer true (knockCtx c) (advance s)) 0 =
      sign ((knockCtx c 0).2 3) * reading (advance s) 0 + sign ((c 0).2 3) * reading s 0 := by
  have l : (knockCtx c 0).2 7 = (c 0).2 3 := (lag (c 0) (hc 0)).2
  have hd := (delayed true (fixed h)).1
  unfold offer
  rw [add, (signedArm _ (fixed h)).2, (signedArm _ hd).2, l]
  change _ + sign ((c 0).2 3) * reading (advance (advance (advance (advance s)))) 0 = _
  rw [four_home h]

/-- **The product family carries.** What the first shows now goes with the state offered, and what the first showed a
knock ago goes with that same state knocked once since. -/
theorem product_is_carried_on (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (h : settled s) :
    reading (offer false (knockCtx c) s) 0 =
      sign ((knockCtx c 0).2 3) * reading s 0 + sign ((c 0).2 3) * reading (advance s) 0 := by
  have l : (knockCtx c 0).2 7 = (c 0).2 3 := (lag (c 0) (hc 0)).2
  have hd := (delayed false h).1
  unfold offer
  rw [add, (signedArm _ h).2, (signedArm _ hd).2, l]
  rfl

end APFSib.Moments
