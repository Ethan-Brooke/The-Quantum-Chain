/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_impulse_statements_for_signed_receiver_tests
title: Impulse in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Impulse161.lean and its original source and build records.
statement: The two columns of any actual captured packet are propagated by exactly the same impulse response, multiplied by their own incoming complex amplitude.
-/
import Definitions.Def_APFSeeker_TheImpulseForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Impulse161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Receiver142 (column component)

private theorem scaleRelay (u v : ℤ) (a : Num4) :
    relay (scale u v a) = scale u v (relay a) := by
  apply Num4.ext <;> simp [scale,relay] <;> ring

private theorem scaleTurn (u v : ℤ) (a : Num4) :
    iTurn (scale u v a) = scale u v (iTurn a) := by
  apply Num4.ext <;> simp [scale,iTurn,turnInPlace,qmul] <;> ring

private theorem scalePow (u v : ℤ) (n : ZMod 4) (a : Num4) :
    iPow n (scale u v a) = scale u v (iPow n a) := by
  unfold iPow
  induction n.val with
  | zero => rfl
  | succ m ih => simpa only [Function.iterate_succ_apply',ih] using scaleTurn u v ((iTurn^[m]) a)

private theorem tickScale (u v : ℤ) (k : Fin 3) (l : V3 → ZMod 4) (f : V3 → Num4) :
    tickThrough k l (fun x => scale u v (f x)) = fun x => scale u v (tickThrough k l f x) := by
  funext p
  simp only [tickThrough,scaleRelay,scalePow]
  rfl

theorem colRun (L : LinksQ) (ks : List (Fin 3)) (f : JField) (b : Bool) (q : V3) :
    column b q (runField L ks f) = runNum L ks (column b q f) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih => simp only [runField,runNum,ih,Receiver142.nextCol]

private theorem runScale (L : LinksQ) (ks : List (Fin 3)) (f : V3 → Num4) (u v : ℤ) :
    runNum L ks (fun x => scale u v (f x)) = fun x => scale u v (runNum L ks f x) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih => simp only [runNum,tickScale,ih]

private theorem onlyScale (p : V3) (u v : ℤ) :
    onlyAt p ⟨0,0,u,v⟩ = fun x => scale u v (onlyAt p ⟨0,0,1,0⟩ x) := by
  funext x; by_cases h : x=p <;> simp [onlyAt,h,scale]

private theorem selected (b : Bool) (q p : V3) (f : JField) :
    column b q (madeFirstF p false f) =
      onlyAt p ⟨0,0,(component b (f p q)).1,(component b (f p q)).2⟩ := by
  funext x; cases b <;> by_cases h : x=p <;> simp [column,madeFirstF,gainFirst,onlyAt,h,zeroJ,swapJ,component]

/-- The two columns of any actual captured packet are propagated by exactly the
same impulse response, multiplied by their own incoming complex amplitude. -/
theorem captured (p dst q : V3) (L : LinksQ) (ks : List (Fin 3)) (b : Bool) (f : JField) :
    column b q (runField L ks (madeFirstF p false f)) dst =
    scale (component b (f p q)).1 (component b (f p q)).2 (response p L ks dst) := by
  rw [colRun,selected,onlyScale,runScale]
  rfl

end Seeker.Impulse161
