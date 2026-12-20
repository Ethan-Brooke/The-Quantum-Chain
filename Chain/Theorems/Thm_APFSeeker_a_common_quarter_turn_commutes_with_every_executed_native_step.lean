/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_a_common_quarter_turn_commutes_with_every_executed_native_step
title: Common phase on actual ordered grid and mark words including writer steps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Common phase on actual ordered grid and mark words including writer steps. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_CrossingTheTwoNativeSchedules261

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF onlyAtJ gainPair zeroJ)
open APFPaper6.TurnRule3

theorem encode (F : JField) : turnField F = field (0,1) F := by
  funext p q
  simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,TwoWays.cmul]

theorem scaleWay (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field (0,1) F) = field (0,1) (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.cmul,TwoWays.gainFirst,
      TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

theorem rotateAct {g h : Ctx} (f : Fr g h) (x : St g) :
    act f (state (0,1) x) = state (0,1) (act f x) := by
  cases f with
  | marks a f => cases f <;> rfl
  | knockBoth a => exact Prod.ext (Prod.ext rfl (CornerScalar.turn _ _)) rfl
  | grid b f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick _ _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick _ _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (scaleWay w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (joint (0,1) _)) = field (0,1) (onlyAtJ p p _)
      rw [CornerScalar.project,CornerScalar.localized]

theorem rotated {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (p : Executes step w x y) :
    Executes step w (state (0,1) x) (state (0,1) y) := by
  induction w with
  | nil => cases p; rfl
  | cons f w ih =>
    obtain ⟨t,⟨ok,rfl⟩,rest⟩ := p
    have u : ∃ z, Executes step (.single f) (state (0,1) x) z :=
      (CornerScalar.word _ (by decide) _ x).mpr ⟨_,_,⟨ok,rfl⟩,rfl⟩
    obtain ⟨_,_,⟨allowed,_⟩,_⟩ := u
    exact ⟨_,⟨allowed,(rotateAct f x).symm⟩,ih rest⟩

end Seeker.Cross261
