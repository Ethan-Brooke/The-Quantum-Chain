/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 156
name: APFSeeker_the_control_statements_for_source_mark_and_grid_motion
title: Control in the source mark and grid motion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 156, Control156.lean and its original source and build records.
statement: Complete crossed controls. Supplying a common apparatus continuation is an experimental change to the 153 offer, not a new dispatcher or a protocol member.
-/
import Definitions.Def_APFSeeker_TheControlForSourceMarkAndGridMotion

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TurnWriter (writeServe)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (preword before)

open Seeker.Route153 (flight arrival)

open Seeker.Receiver153 (listen)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.TwoHomes145 (remote)

open Seeker.Current155 (integrated wordTicks)

namespace Seeker.Control156

private theorem arrivalData (n : Fin 4) (sender route : Bool) :
    let s := before n sender
    integrated (wordTicks route) s.1.2 remote remote = (if route then 0 else 512) ∧
      (runs (APFOne.TurnWriter.writer remote) (arrival route s) ↔ route = false) := by
  dsimp only
  constructor
  · have eqGrid := (FarSignal152.launchGrid n sender).trans (FarSignal152.launchGrid n route).symm
    rw [congrArg Prod.snd eqGrid]
    exact (Current155.delivered n route).1
  · exact Route153.writerIff _ _ (FarSignal152.launchGrid n sender)

/-- Complete crossed controls. Supplying a common apparatus continuation is an
experimental change to the 153 offer, not a new dispatcher or a protocol member. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4, ∀ sender : Bool,
      (∀ offered z, Executes step (Source153.offer offered) (before n sender) z ↔
        offered = sender ∧ z = before n sender) ∧
      (∀ route, Complete C hr b (travel n sender route) (arrival route (before n sender)) ∧
        integrated (wordTicks route) (before n sender).1.2 remote remote = (if route then 0 else 512) ∧
        (runs (APFOne.TurnWriter.writer remote) (arrival route (before n sender)) ↔ route = false)) ∧
      FarSignal152.Receipt C hr b ((travel n sender false).append listen) (remoteEnd (before n sender)) ∧
      (¬ ∃ z, Executes step ((travel n sender true).append listen) (launch b) z) := by
  obtain ⟨orig,n,hphase,served,_⟩ := Series150.named C hc hr b 0
  refine ⟨orig, Set.mem_singleton _, Anchored130.writerProtocol C hr remote,n, ?_⟩
  intro sender
  have source := (Signal152.carry C hr b n served sender).1
  have go (r : Bool) :
      Complete C hr b (travel n sender r) (arrival r (before n sender)) := by
    apply Trial152.appendPaid C hr b _ _ _ _ source
    · exact Route153.flies _ _
    · rw [Route153.cost]
      exact Finset.empty_subset _
    · exact Route153.task C hr _ _ source.2.2.1
  refine ⟨fun k z => Source153.offerIff n (Trial152.sourcePhase n hphase) sender k z,
    fun r => ⟨go r, arrivalData n sender r⟩, ?_, ?_⟩
  · exact Receiver153.registered C hr b _ _ (FarSignal152.launchGrid n sender)
      (go false).1 (go false).2.2.2.1
  · rintro ⟨z,h⟩
    obtain ⟨mid,ran,rest⟩ := (executes_append step _ _ _ _).mp h
    obtain rfl := Trial150.sameEnd ran (go true).1
    exact Receiver153.darkStop _ (FarSignal152.launchGrid n sender) z rest

end Seeker.Control156
