/-
name: APFAuditor_with_two_headings_on_each_side_the_three_conditions_can_all_be_met_and_the_turns_of_the_two_differ_and_changing_one_members_headings_over_is_what_fails
title: With two headings on each side the three conditions can all be met and the turns of the two differ, and changing one member's headings over is what fails
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 297, on builder 633, Closet 7ded3dea7, auditor/297/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is
 changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exactClosure, passes: the reading M of four raw blocks (ac, a conj d, conj b c, conj of bd) meets closure under the knock of its rings, change-over, and both knocking (`FourHold`).
 2. separate: even a knock of each alone reaches what M reads as an additive change that goes with the knock. fails: and the two are not the same.
 3. pure: the knock of the rings of M on a held pair is M of another held pair.
 4. test, heldFailure: the sign of the first member's second heading reaches M as such a change; changing that member's two headings over does not, and two held pairs show it.
note: So row 4457 and row 4448 hold on one raw block and do not extend to four by these conditions alone. No physical realization of M is claimed. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions
import Theorems.Thm_APFSib_if_the_rings_of_two_knocked_once_still_hold_a_sum_of_pairs_and_changing_over_and_both_knocking_reach_what_they_hold_as_holds_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock

set_option autoImplicit false

namespace APFAuditor.Four297

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

variable {W : Type*} [AddCommGroup W]

theorem base :
    (∀ w, K4 (K4 w) = -w) ∧ ∀ (n : ℤ) (w : Out), n ≠ 0 → n • w = 0 → w = 0 := by
  refine ⟨fun w => ?_, fun n w hn eq => ?_⟩
  · ext <;> simp [K4,rings,ring]
  · have f := ring_turns_over.2 n
    exact Prod.ext (Prod.ext (f w.1.1 hn (congrArg (fun p : Out => p.1.1) eq))
       (f w.1.2 hn (congrArg (fun p : Out => p.1.2) eq)))
      (Prod.ext (f w.2.1 hn (congrArg (fun p : Out => p.2.1) eq))
       (f w.2.2 hn (congrArg (fun p : Out => p.2.2) eq)))

/-- Exact closure, including a return supported on the same blocks. -/
theorem exactClosure (A : Blocks) :
    M ((turnFirst A.1.1,turnFirst A.1.2),(-turnFirst A.2.1,-turnFirst A.2.2)) = K4 (M A) := by
  ext <;> simp [K4,M,over,turnFirst,theProduct,barZ,theMirror,rings,ring] <;> ring

theorem passes : FourHold K4 M := by
  refine ⟨fun A => ⟨1,one_ne_zero,_,(exactClosure A).trans (one_smul ℤ _).symm⟩,
    ⟨swapO, fun w => rfl, fun A => ?_⟩, ⟨turnBoth,fun w => ?_,fun A => ?_⟩⟩
  · ext <;> simp [swapO,M,over,across,theProduct,barZ,theMirror] <;> ring
  · ext <;> simp [turnBoth,K4,rings,ring]
  · ext <;> simp [turnBoth,M,together,mapBlocks,both,turnFirst,turnSecond,over,theProduct,barZ,theMirror] <;> ring

theorem separate : reaches K4 M left ∧ reaches K4 M right := by
  refine ⟨⟨turnA,fun w => ?_,fun A => ?_⟩,⟨turnB,fun w => ?_,fun A => ?_⟩⟩
  · ext <;> simp [turnA,K4,rings,ring]
  · ext <;> simp [turnA,M,left,mapBlocks,turnFirst,over,theProduct,barZ,theMirror,ring] <;> ring
  · ext <;> simp [turnB,K4,rings,ring]
  · ext <;> simp [turnB,M,right,mapBlocks,turnSecond,over,theProduct,barZ,theMirror,ring] <;> ring

/-- The exact preimage for each pure pair is itself a pure pair. -/
theorem pure (a b c d : ZMod 4) :
    M (held (a+1) (b+3) c d) = K4 (M (held a b c d)) := by
  have back : ∀ u v, joint (u+3,v) = -turnFirst (joint (u,v)) := by decide
  have front (u v) := (they_are_the_knocks u v).1
  rw [← exactClosure]
  simp only [held,front,back]

theorem heldFailure :
    M (held 0 0 0 0) = M (held 1 3 3 1) ∧
    M (reindex (held 0 0 0 0)) ≠ M (reindex (held 1 3 3 1)) := by decide

theorem fails : M (left sample) ≠ M (right sample) := by decide

/-- The row sign is transported. Reindexing one operand fails even as
a well-defined function on the readings. -/
theorem test :
    reaches K4 M sign ∧ ¬∃ p : Out → Out, ∀ A, M (reindex A) = p (M A) := by
  refine ⟨⟨(AddMonoidHom.id (Z × Z)).prodMap (-AddMonoidHom.id (Z × Z)),fun w => ?_,fun A => ?_⟩,?_⟩
  · ext <;> simp [K4,rings,ring]
  · ext <;> simp [sign,M,over,theProduct,barZ,theMirror] <;> ring
  · rintro ⟨p,h⟩
    let X : Blocks := ((e00 + e11,0),(0,0))
    have eq : M X = M 0 := by decide +revert
    have ne : M (reindex X) ≠ M (reindex 0) := by decide +revert
    exact ne (by rw [h,h,eq])

end APFAuditor.Four297
