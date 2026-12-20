/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_a_positive_use_and_three_native_partner_knocks_return_the_paid_class_while_the_raw_form_grows
title: A source circuit can be read and then closed with only partner knocks while the raw crossing count increases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: A source circuit can be read and then closed with only partner knocks while the raw crossing count increases. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_common_extension_after_any_whole_number_of_cycles_restores_the_cleared_profile

set_option autoImplicit false

namespace Seeker.Raw289

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

theorem nativeClose (h : served C hr b w s (p,q)) (t : List Bool)
    (e : knocks t % 4 = 0) (d : occurs t = true) :
    let l := w.append clearW
    let x := cleared s
    let v := (l.append (history true t)).append positive
    let z := doneAt true t x
    let y := closeAt z
    served C hr b v z (p,target true (target false q)) ∧
    residual C z ≠ residual C x ∧
    served C hr b (v.append closeW) y (p,target false q) ∧
    joined C hr b l (v.append closeW) x y ∧
    rawDepth y = rawDepth x + knocks t ∧ y ≠ x ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(v.append closeW).append positive⟩ := by
  obtain ⟨r,k,_⟩ := useAndReturn h t e d
  have z := closeRun r
  have lo := (partnerFinish false q).2.1
  rw [(turnsBack _ lo).2] at z
  have g := identicalSource (cleared s) true t
  have f := unchanged (doneAt true t (cleared s))
  refine ⟨r,k,z,Own281.samePhase (arm h) z (f.2.trans g.2).symm,
    f.1.trans (fullDepth true t (cleared s)),?_,fun a =>
      Bool.false_ne_true (lo.symm.trans ((feedbackRead z).1.mp a))⟩
  intro a
  have pos (v : List Bool) (hv : occurs v = true) : 0 < knocks v := by
    induction v with
    | nil => contradiction
    | cons c u ih =>
      cases c
      · exact ih hv
      · exact Nat.succ_pos _
  have gt : rawDepth (cleared s) < rawDepth (cleared s) + knocks t :=
    Nat.lt_add_of_pos_right (pos t d)
  have eq := f.1.trans (fullDepth true t (cleared s))
  exact (ne_of_lt gt) ((congrArg rawDepth a).symm.trans eq)

theorem stillDifferent {v : LocalWord} {z : Room}
    (h : served C hr b w s (p,q)) (u : served C hr b v z (p,target true q))
    (lo : input q = false) (t : List Own281.Move) :
    Complete C hr b (w.append (Own281.spell t)) (Own281.run t s) ∧
    Complete C hr b (v.append (Own281.spell t)) (Own281.run t z) ∧
    residual C (Own281.run t s) ≠ residual C (Own281.run t z) := by
  have a := Own281.runPaid h t
  have k := Own281.runPaid u t
  refine ⟨a.1,k.1,fun e => ?_⟩
  have eq := Own281.injective t (Frame194.recover a k e)
  have f := congrArg (fun j : Pair => input j.2) eq
  exact Bool.false_ne_true (lo.symm.trans (f.trans (partnerFinish true q).2.1))

end Seeker.Raw289
