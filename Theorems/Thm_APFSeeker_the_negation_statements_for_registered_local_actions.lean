/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_negation_statements_for_registered_local_actions
title: Negation in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Negation146.lean and its original source and build records.
statement: Establishes negation results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheNegationForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF JField onlyAtJ gainPair zeroJ)

namespace Seeker.Exchange146

theorem negTwice {g : Ctx} (x : St g) : neg (neg x) = x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [neg,CornerScalar.state,CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

private theorem negWay (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (CornerScalar.field (-1,0) F) = CornerScalar.field (-1,0) (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,CornerScalar.field,CornerScalar.joint,CornerScalar.num,
      TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

private theorem negAct {g h : Ctx} (f : Fr g h) (x : St g) :
    act f (neg x) = neg (act f x) := by
  cases f with
  | marks _ a => cases a <;> rfl
  | knockBoth _ => exact Prod.ext (Prod.ext rfl (CornerScalar.turn _ _)) rfl
  | grid _ k =>
    cases k with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick (-1,0) _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick (-1,0) _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (negWay w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (CornerScalar.joint (-1,0) _)) = CornerScalar.field (-1,0) (onlyAtJ p p _)
      rw [CornerScalar.project,CornerScalar.localized]

theorem negRun {g h : Ctx} (w : Word Fr g h) (x : St g) (z : St h) :
    Executes step w x z → Executes step w (neg x) (neg z) := by
  induction w with
  | nil => exact congrArg neg
  | cons f u ih =>
    rintro ⟨_,⟨ok,rfl⟩,tail⟩
    have ready : ∃ t, Executes step (.single f) x t := ⟨_,_,⟨ok,rfl⟩,rfl⟩
    obtain ⟨_,_,⟨guard,_⟩,_⟩ := (CornerScalar.word (-1,0) (by decide) (.single f) x).2 ready
    exact ⟨neg (act f x),⟨guard,(negAct f x).symm⟩,ih _ _ tail⟩

end Seeker.Exchange146
