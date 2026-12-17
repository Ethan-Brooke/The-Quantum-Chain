/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_the_two_unmeasured_moves_run_in_either_order_and_the_clocks_finish_without_another_key
title: Two native ticks reach the same room in either order before any detector acts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Two native ticks reach the same room in either order before any detector acts. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem freeHops (s : Room) :
    step _ _ out s (past s) ∧ step _ _ across (past s) (joined s) ∧
    (past s).1.2 = split s.1.2 ∧ (joined s).1.2 = mix s.1.2 ∧
    Executes step hops s (joined s) ∧ charge hops = ∅ :=
  ⟨⟨trivial,rfl⟩,⟨trivial,rfl⟩,rfl,rfl,⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

theorem reverse (s : Room) :
    let w : Word Fr gTwo both := .cons Pre128.t0 (.single (.grid _ (.tick2 (1,0))))
    Executes step w s (joined s) ∧ charge w = ∅ := by
  intro w
  refine ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,?_⟩,rfl⟩
  change ((s.1.1,tickSecond 1 (tickFirst 1 s.1.2)),s.2) =
    ((s.1.1,tickFirst 1 (tickSecond 1 s.1.2)),s.2)
  rw [FieldLap130.ticksCommute]

theorem finish (s : St both) : Executes step close s (endRoom s) ∧ charge close = ∅ :=
  ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

theorem launchCost : charge launch = keys := by
  rw [launch,charge_append,Coupling.cost.2.1,(freeHops (flatFinish named83)).2.2.2.2.2,
    Finset.union_empty]

theorem passiveCost : charge passive = keys := by
  rw [passive,charge_append,launchCost,(finish here).2,Finset.union_empty]

theorem onTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Bool) :
    Executes step launch (start k) here := by
  have a := (Homes223.original C hc hr k).2.2.2.2.1
  exact (executes_append step _ _ _ _).mpr ⟨_,a,(freeHops _).2.2.2.2.1⟩

end Seeker.Fork240
