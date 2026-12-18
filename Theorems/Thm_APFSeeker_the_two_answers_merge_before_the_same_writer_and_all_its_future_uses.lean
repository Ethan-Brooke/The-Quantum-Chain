/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_two_answers_merge_before_the_same_writer_and_all_its_future_uses
title: Opposite answers at one time have literally equal rooms after reset and equal admission for every continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: Opposite answers at one time have literally equal rooms after reset and equal admission for every continuation. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_reset_loses_the_second_heading_before_the_writer_runs

set_option autoImplicit false

namespace Seeker.Write259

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
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem toResetCost (m n : Memory) (i j : Bool) :
    charge (toReset m i) = charge (toReset n j) := by
  simp only [toReset,charge_append,(Gate258.leadRun m i).2,(Gate258.leadRun n j).2]

theorem identicalUse (C : NNReal) (d e f : D) (i : Bool) {g : Ctx} (v : Word Fr gTwo g) :
    let m := canonical97 d e
    let n := canonical97 d f
    (InClass C gTwo (src m) ⟨g,(toReset m i).append v⟩ ↔
     InClass C gTwo (src n) ⟨g,(toReset n i).append v⟩) ∧
    (∀ z, Executes step ((toReset m i).append v) (src m) z ↔
      Executes step ((toReset n i).append v) (src n) z) := by
  intro m n
  have eq : cleared m i = cleared n i := lost d e f i
  have suffix (z : St g) : Executes step ((toReset m i).append v) (src m) z ↔
      Executes step ((toReset n i).append v) (src n) z := by
    rw [splitAfter (resetReached m i),splitAfter (resetReached n i),eq]
  refine ⟨?_,suffix⟩
  change ((∃ y, Executes step ((toReset m i).append v) (src m) y) ∧
    calibration gTwo (charge ((toReset m i).append v)) ≤ cap C gTwo) ↔
    ((∃ y, Executes step ((toReset n i).append v) (src n) y) ∧
    calibration gTwo (charge ((toReset n i).append v)) ≤ cap C gTwo)
  rw [charge_append,charge_append,toResetCost m n i i]
  exact and_congr_left (fun _ => exists_congr suffix)

theorem conflict (d : D) (i : Bool) :
    agrees (arrive (canonical97 d d) i) ↔
    ¬ agrees (arrive (canonical97 d (rev d)) i) := by
  have p : savedBit (canonical97 d d) = true := by simp [onMarks]
  have q : savedBit (canonical97 d (rev d)) = false := by
    rw [onMarks]
    exact (show ∀ a : Bool, (a == !a) = false by decide) d.1
  rw [Gate258.matchIff,Gate258.matchIff,p,q]
  cases i <;> decide

theorem sameRecord (d e f : D) (i : Bool) :
    record (canonical97 d e) i = record (canonical97 d f) i :=
  congrArg (fun x => written (FieldLap130.afterLap false x)) (lost d e f i)

theorem noDecoder (d : D) (i : Bool) (P : Room → Prop) :
    ¬ ∀ e, P (record (canonical97 d e) i) ↔ agrees (arrive (canonical97 d e) i) := by
  intro h
  have t := h d
  rw [sameRecord d d (rev d) i] at t
  exact iff_not_self (((h (rev d)).symm.trans t).trans (conflict d i))

end Seeker.Write259
