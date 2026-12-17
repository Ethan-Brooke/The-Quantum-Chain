/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_shared_preparation_runs_twice_before_the_home_selector
title: Both returns execute on the same original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: Both returns execute on the same original trial. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_both_home_registration_is_one_common_executed_preparation

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem link {w v : Word Fr gTwo gTwo} {x y z : Room}
    (u : Executes step w x y) (t : Executes step v y z) :
    Executes step (w.append v) x z :=
  (executes_append step w v x z).mpr ⟨y,u,t⟩

theorem prepared (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) :
    Executes step prepare (FirstPairRecord.start site b m) (source m) ∧
      (source m).1.2 = common := by
  have e := First224.stageRun C hc hr b true m
  have r := viaRun (cut true m) (.inl (startField m))
  have h := choose (back (cut true m)) r.2 false
  have t := viaRun (put site false (back (cut true m))) (.inr h.2)
  simp only [prepare,source,middle]
  exact ⟨link (link (link e r.1) h.1) t.1,t.2⟩

end Seeker.Relative225
