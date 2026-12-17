/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_preparing_the_knock_and_extending_its_history_keep_the_whole_three_key_union
title: Complete pricing for the preparation and each extension over the original three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Domain089 and Trial150 on the actual settled room. Closed histories use Price086 and Close124.
statement: The complete prefix preserves the task, exact posted marks and original keys for arbitrary prior knocks. Extending by a cheap executed word which satisfies the task keeps this bill with both future guards.
-/
import Definitions.Def_APFSeeker_TwoConsecutiveKnocksTestedOnTheirLastChangingMarks

set_option autoImplicit false

namespace Seeker.Time185
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Pair083 (named83)

theorem chargeAtEnd (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (z : Room) (go : Executes step w (launch b) z)
    (task : satisfies C hr z) (total : charge w = keys)
    (bound : calibration gTwo keys ≤ cap C gTwo) : Complete C hr b w z := by
  refine ⟨go,⟨⟨_,go⟩,?_⟩,task,total,?_,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rwa [total]
  · intro ε
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [total,ServingMotion.exact_bill site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ go,total]

theorem beforeTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : ℕ) : Complete C hr b (startLeg k n) (reached k n home) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,allowed,spent,_,task,_,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  apply chargeAtEnd
  · exact (executes_append step _ _ _ _).mpr ⟨_,served,Prepare150.runs k home n⟩
  · exact Prepare150.task C hr k n _ (Knock132.ownAtSettlement named83) task
  · rw [startLeg,charge_append,spent,Finset.union_eq_left.mpr (Prepare150.cost k n)]
  · have bound := allowed.2
    change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at bound
    rwa [spent] at bound

theorem addRun (C : NNReal) (hr : Respects C) (b : Bool)
    (w v : LocalWord) (z y : Room) (done : Complete C hr b w z)
    (hv : Executes step v z y) (cheap : charge v ⊆ keys) (task : satisfies C hr y) :
    Complete C hr b (w.append v) y := by
  obtain ⟨run,ad,_,paid,_,_⟩ := done
  apply chargeAtEnd
  · exact (executes_append step w v (launch b) y).mpr ⟨z,run,hv⟩
  · exact task
  · rw [charge_append,paid,Finset.union_eq_left.mpr cheap]
  · have bound := ad.2
    change calibration gTwo (charge w) ≤ cap C gTwo at bound
    rwa [paid] at bound

theorem namedScratch (k : Fin 2) (n : ℕ) :
    (reached k n home).2.1 0 = scratch := by
  have h := Scratch150.scratchNamed k n
  rw [Scratch150.midpointOwn] at h
  exact h

theorem drawn (k : Fin 2) (n : ℕ) (i : Fin 2) :
    value ((reached k n home).2.1 i) = true := by
  rw [Prepare150.own]
  exact Knock132.ownAtSettlement named83 i

end Seeker.Time185
