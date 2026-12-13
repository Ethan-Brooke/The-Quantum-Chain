/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_every_native_action_carries_a_common_scalar_through_the_complete_room
title: The native action commutes with a common scalar on the complete field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5 and the original native B06 grid fragment and word semantics.
statement: Each grid making and tick, mark move and coupled knock carries the common scalar through to the whole resulting room.
-/
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne APFOne.CornerScalar
namespace Seeker.RecordPhase135

private theorem making (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field n F) = field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

theorem actionScale (n : ℤ × ℤ) {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) :
    APFOne.act f (state n x) = state n (APFOne.act f x) := by
  cases f with
  | marks _ f => cases f <;> rfl
  | knockBoth _ => exact Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl
  | grid _ f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (tick n _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (tick n _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (making n w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (joint n _)) = field n (onlyAtJ p p _)
      rw [CornerScalar.project,CornerScalar.localized]

end Seeker.RecordPhase135
