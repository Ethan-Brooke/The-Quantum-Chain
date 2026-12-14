/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_native_exchange_statements_for_registered_local_actions
title: Native exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, NativeExchange146.lean and its original source and build records.
statement: Establishes native exchange results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheNativeExchangeForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (JField)

namespace Seeker.Exchange146

theorem twiceKey (k : TiedGrid.Rc) : keySwap (keySwap k) = k := by
  rcases k with ⟨w,p,a,s⟩ | ⟨p,a,b,s⟩
  · cases w <;> rfl
  · rfl

theorem wayKey (c : GCtx) (w : Bool) (p : V3) (s : Bool) :
    keySwap (TiedGrid.wayRec w c p s) = TiedGrid.wayRec (!w) (cg c) p s := by cases w <;> rfl

theorem pairKey (c : GCtx) (p : V3) (s : Bool) :
    keySwap (TiedGrid.pairRec c p s) = TiedGrid.pairRec (cg c) p s := rfl

theorem roomTwice {g : Ctx} (x : St g) : room (room x) = x := by
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ rfl
  funext k
  exact congrArg x.1.1 (twiceKey k)

theorem roomInj {g : Ctx} : Function.Injective (@room g) := by
  intro a b h
  exact (roomTwice a).symm.trans ((congrArg (@room (cx g)) h).trans (roomTwice b))

private theorem bookUpdate (b : TiedGrid.Rc → Bool) (k : TiedGrid.Rc) :
    Function.update (fun r => b (keySwap r)) (keySwap k) true =
      fun r => Function.update b k true (keySwap r) := by
  funext r
  by_cases h : r = keySwap k
  · subst r
    rw [Function.update_self,twiceKey,Function.update_self]
  · have hh : keySwap r ≠ k := fun he => h ((twiceKey r).symm.trans (congrArg keySwap he))
    rw [Function.update_of_ne h,Function.update_of_ne hh]

theorem runFrag {g h : Ctx} (f : Fr g h) (x : St g) :
    runs (frag f) (room x) ↔ runs f x := by
  cases f with
  | marks _ _ => rfl
  | knockBoth _ => rfl
  | grid _ k =>
    cases k with
    | tick1 => rfl
    | tick2 => rfl
    | rd w p s =>
      cases w <;> rfl
    | rdPair p s =>
      rfl
    | mk w p s => exact flipOpen w p s _
    | mkPair p s => exact flipPairOpen p s _

theorem actFrag {g h : Ctx} (f : Fr g h) (x : St g) :
    act (frag f) (room x) = room (act f x) := by
  cases f with
  | marks _ _ => rfl
  | knockBoth _ => exact Prod.ext (Prod.ext rfl (flipTurn _)) rfl
  | grid _ k =>
    cases k with
    | tick1 => rfl
    | tick2 => rfl
    | rd _ _ _ => rfl
    | rdPair _ _ => rfl
    | mk w p s =>
      rename_i c m
      refine Prod.ext ?_ rfl
      refine Prod.ext ?_ (flipMake w p s _)
      cases w
      · exact bookUpdate x.1.1 (TiedGrid.wayRec false c p s)
      · exact bookUpdate x.1.1 (TiedGrid.wayRec true c p s)
    | mkPair p s =>
      rename_i c m
      refine Prod.ext ?_ rfl
      refine Prod.ext ?_ (flipPairMake p s _)
      exact bookUpdate x.1.1 (TiedGrid.pairRec c p s)

theorem exactWord {g h : Ctx} (w : Word Fr g h) (x : St g) (z : St h) :
    Executes step (word w) (room x) (room z) ↔ Executes step w x z := by
  induction w with
  | nil => exact ⟨fun h => roomInj h, congrArg room⟩
  | cons f u ih =>
    constructor
    · rintro ⟨_,⟨ok,rfl⟩,tail⟩
      rw [actFrag] at tail
      exact ⟨_,⟨(runFrag f x).1 ok,rfl⟩,(ih _ _).1 tail⟩
    · rintro ⟨_,⟨ok,rfl⟩,tail⟩
      refine ⟨_,⟨(runFrag f x).2 ok,rfl⟩,?_⟩
      rw [actFrag]
      exact (ih _ _).2 tail

theorem possibleWord {g h : Ctx} (w : Word Fr g h) (x : St g) :
    (∃ t, Executes step (word w) (room x) t) ↔ ∃ t, Executes step w x t := by
  constructor
  · rintro ⟨z,ran⟩
    refine ⟨@room (cx h) z,(exactWord w x (@room (cx h) z)).1 ?_⟩
    have e : @room h (@room (cx h) z) = z := roomTwice z
    exact e.symm ▸ ran
  · rintro ⟨z,ran⟩
    exact ⟨room z,(exactWord _ _ _).2 ran⟩

end Seeker.Exchange146
