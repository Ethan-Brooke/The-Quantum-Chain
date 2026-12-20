/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_two_native_hops_carry_the_alternating_sign_across_the_four_output_positions
title: The spatially separated corner carries the stripe and the two actual hops preserve the original bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The spatially separated corner carries the stripe and the two actual hops preserve the original bill. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_raw_field_sets_the_delay_while_neither_original_observations_nor_service_force_it

set_option autoImplicit false

namespace Seeker.Origin248

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Source242 (bar stripe conjugate conjugateFirst conjugateSecond)
open Seeker.Fork240 (mix hops joined freeHops pos both)
open APFPaper6.TwoWaysGrid (JField)

theorem acrossSites (d : ℤ) (F : JField) :
    mix (conjugate d F) = conjugate (d+2) (mix F) := by
  unfold mix Fork240.split
  rw [conjugateSecond,conjugateFirst]
  rw [show d + 1 + 1 = d + 2 by omega]

/-- For the challenge at index zero, equal travel directions keep
the negative stripe and unequal directions get its opposite. -/
theorem fourOutputs (F : JField) (a b : Bool) :
    mix (conjugate 0 F) (pos a) (pos b) =
      bar (a == b) (mix F (pos a) (pos b)) := by
  rw [acrossSites]
  cases a <;> cases b <;> rfl

theorem pastFinish (C : NNReal) (hr : Respects C) {x : Room}
    {w : Word Fr gTwo gTwo} {m : Memory} {i : Bool}
    (t : trial C hr x w m i) (d : ℤ) :
    let u := w.append served
    let y := ready (launch (factors i i))
    history C hr x u y keys 3 ∧
    Executes step (u.append hops) x (joined y) ∧
    charge (u.append hops) = keys ∧
    InClass C gTwo x ⟨both,u.append hops⟩ ∧
    joined (partner d y) = partner (d+2) (joined y) ∧
    ∀ {g : Ctx} (v : Word Fr both g), InClass C gTwo x ⟨g,(u.append hops).append v⟩ ↔
      (∃ z, Executes step v (joined y) z) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro u y
  have p := finishAccount t
  obtain ⟨_,_,_,_,e,k⟩ := freeHops y
  have ex := (executes_append step u hops x _).mpr ⟨_,p.1,e⟩
  have key : charge (u.append hops) = keys := by
    rw [charge_append,k,Finset.union_empty]
    exact p.2.2.1
  refine ⟨p,ex,key,⟨⟨_,ex⟩,?_⟩,Prod.ext (Prod.ext rfl (acrossSites d y.1.2)) rfl,?_⟩
  · change calibration gTwo (charge (u.append hops)) ≤ cap C gTwo
    rw [key,Fork240.basic]
    exact p.2.2.2.2.1.mp t.2.2.2.2.2.2.2.1
  · intro g v
    have same := p.2.2.2.2.2 (hops.append v)
    rw [charge_append,k,Finset.empty_union] at same
    rw [Word.append_assoc]
    apply same.trans
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨z,f⟩
      obtain ⟨s,r,q⟩ := (executes_append step _ _ _ _).mp f
      have ss : s = joined y := by
        obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,endStep⟩ := r
        exact Eq.symm endStep
      rw [ss] at q
      exact ⟨_,q⟩
    · rintro ⟨z,f⟩
      exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,e,f⟩⟩

end Seeker.Origin248
