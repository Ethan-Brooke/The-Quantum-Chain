/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_a_dark_input_and_one_certain_prefix_fix_any_sequential_effect_without_a_product_postulate
title: A forbidden first stage and the reading after a certain first stage determine every sequential effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: A forbidden first stage and the reading after a certain first stage determine every sequential effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_blocked_physical_controls_fix_every_compatible_binary_effect
import Theorems.Thm_APFSeeker_the_successful_word_can_be_repeated_and_excludes_the_other_on_the_reached_receiver

set_option autoImplicit false

namespace Seeker.Serial315
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem thin (p : paid C hr x w s) {E : Mx 2} (a : valid E)
    (dark : chance s E = 0) :
    E = chance (opposite s) E • screen s := by
  have z := kills a (received s) ((halved s _).trans dark)
  have left := congrArg Matrix.conjTranspose z
  rw [conjTranspose_mul,(rayData (received s)).1,a.1.1.eq,conjTranspose_zero] at left
  have h := compression (received (opposite s)) a.1
  rw [target p,show state (received (opposite s)).1 E = _ from halved (opposite s) E] at h
  have u : screen s * E = E := by rw [screen,sub_mul,one_mul,left,sub_zero]
  have v : E * screen s = E := by rw [screen,mul_sub,mul_one,z,sub_zero]
  rwa [u,v] at h

theorem uniqueSerial (hc : 1 ≤ C) (p : paid C hr x w s)
    {n : ℕ} (ref : alignedAt n (opposite s)) (u : Offer) {A E : Mx 2}
    (a : valid A) (e : valid E)
    (feasible : 0 < chance s E → remaining C x w ⟨gTwo,(stageWord s n).append u⟩)
    (certain : chance (opposite s) E = chance (landed s n (opposite s)) A) :
    E = screen s * A * screen s := by
  have dark : chance s E = 0 := by
    refine le_antisymm (not_lt.mp ?_) (by rw [← halved]; exact (stateBounds (received s) e).1)
    intro h
    obtain ⟨t,run⟩ := (p.2.2.2.2.2 _).mp (feasible h) |>.1
    obtain ⟨v0,f,_⟩ := (executes_append step (stageWord s n) u s t).mp run
    obtain ⟨v1,g,_⟩ := (executes_append step (ask s) (turns n) s v0).mp f
    exact excluded hc p ⟨v1,g⟩
  have q := turnPaid (turnPaid p 0) 0
  have one : chance (opposite s) (screen s) = 1 := by
    rw [← target p,← halved]
    exact (rayData (received (opposite s))).2.2.2
  have go : 0 < chance (opposite s) (screen s) := by rw [one]; norm_num
  have eq := (conditionalRead hc q ref (target p).symm go a).2.1
  exact (thin p e dark).trans ((congrArg (fun t : ℝ => t • screen s) certain).trans eq.symm)

end Seeker.Serial315
