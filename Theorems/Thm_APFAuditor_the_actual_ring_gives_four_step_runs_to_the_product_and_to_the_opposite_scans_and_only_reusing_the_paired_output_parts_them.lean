/-
name: APFAuditor_the_actual_ring_gives_four_step_runs_to_the_product_and_to_the_opposite_scans_and_only_reusing_the_paired_output_parts_them
title: The actual ring gives four-step runs to the product and to the opposite scans, and only reusing the paired output parts them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The settled ring at 00 runs 00, 10, 11, 01 and home, on its own marks and drive.
 2. The product by i, in either place, follows it.
 3. Under the opposite rule both inputs still make real four-step runs of related values. Reusing the paired output does not.
note: The start 00 read as 1 is a choice of chart. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheSettledRingAsAFourValuedAxisAndItsStart
import Theorems.Thm_APFAuditor_if_each_place_with_some_fixed_partner_comes_back_at_four_and_not_at_two_the_rule_is_the_product_and_any_grouping_is_one
import Definitions.Def_APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing

set_option autoImplicit false

namespace Auditor255

open APFSib.Liar APFSib.Joining APFCalculus LawsOfForm

theorem rawStart :
    eightStep start.1 start.2 = start.2 ∧
    axis start = 1 ∧ axis (turn start) = i ∧ axis (turn (turn start)) = -1 ∧
    axis (turn (turn (turn start))) = -i ∧ turn (turn (turn (turn start))) = start := by
  decide

/-- Exhaust the 512 drive-register states, applying only at a fixed point. -/
theorem rawStep (a : Bool) (s : Fin 8 → Bool) (hs : eightStep a s = s) :
    axis (turn (a,s)) = i * axis (a,s) := by
  rw [every_state_is_a_ring_of_eight_sides s] at hs ⊢
  generalize s 0 = b₀ at hs ⊢
  generalize s 1 = b₁ at hs ⊢
  generalize s 2 = b₂ at hs ⊢
  generalize s 3 = b₃ at hs ⊢
  generalize s 4 = b₄ at hs ⊢
  generalize s 5 = b₅ at hs ⊢
  generalize s 6 = b₆ at hs ⊢
  generalize s 7 = b₇ at hs ⊢
  revert hs a b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

theorem actualForward :
    OnRing (fun x => times x i) ∧ OnRing (fun y => times i y) := by
  constructor
  · exact ⟨start,axis,rawStart.1,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨start,axis,rawStart.1,by decide,by decide,by decide,by decide,by decide⟩

/-- Even at every settled cut, both input scans make real four-step
    cycles of the related values. Reusing the paired output is different. -/
theorem oppositeScans (a b : Bool) (s t : Fin 8 → Bool)
    (hs : eightStep a s = s) (ht : eightStep b t = t) :
    forthBack (axis (turn (a,s))) (axis (b,t)) =
      i * forthBack (axis (a,s)) (axis (b,t)) ∧
    forthBack (axis (a,s)) (axis (turn (b,t))) =
      -(i * forthBack (axis (a,s)) (axis (b,t))) := by
  rw [rawStep a s hs, rawStep b t ht]
  exact scanFails.2.1 _ _

/-- Same preparation in all three positions. Same intrinsic turn. One
    live feedback slot. Reversing the other slot breaks regrouping. -/
theorem sameRaw :
    let q := axis (turn (turn (turn start)))
    OnRing (fun x => forthBack x q) ∧
    (∀ w, ¬ OnRing (fun y => forthBack w y)) ∧
    forthBack (forthBack q q) q = i ∧ forthBack q (forthBack q q) = -i ∧
    ¬ NoFirstToJoin forthBack := by
  dsimp only
  refine ⟨⟨start,axis,rawStart.1,by decide,by decide,by decide,
    by decide,by decide⟩,fun w h => scanFails.2.2.2.1 w (fromRing _ h),?_⟩
  exact ⟨by decide,by decide,scanFails.2.2.2.2.2.2⟩

end Auditor255
