/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_the_trial_statements_for_matched_flights_and_remote_reception
title: Trial in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Trial153.lean and its original source and build records.
statement: Crossed controls: if a schedule is supplied without its source guard, the receiver responds to that schedule regardless of which sender mark is present. The actual two matched flights have the same whole book and the same eight raw receiving gate forms before their common writer is offered.
-/
import Definitions.Def_APFSeeker_TheTrialForMatchedFlightsAndRemoteReception

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Signal152 (preword before)

open Seeker.Route153 (flight arrival)

open Seeker.Receiver153 (listen)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Pair083 (named83)

namespace Seeker.Trial153

theorem cutIff (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (p : Prepare150.atPhase 0 (Trial152.sourceEnd n) 0) (t k : Bool)
    (old : Complete C hr b (preword n t) (before n t)) (z : Room) :
    Executes step (toReceiver n t k) (launch b) z ↔ k = t ∧ z = arrival k (before n t) := by
  constructor
  · intro all
    obtain ⟨s,ran,rest⟩ := (executes_append step _ _ _ _).mp all
    obtain rfl := Trial150.sameEnd ran old.1
    obtain ⟨a,off,go⟩ := (executes_append step _ _ _ _).mp rest
    obtain ⟨matchKey,rfl⟩ := (Source153.offerIff n p t k a).mp off
    exact ⟨matchKey,Trial150.sameEnd go (Route153.flies k _)⟩
  · rintro ⟨matchKey,rfl⟩
    subst k
    exact (executes_append step _ _ _ _).mpr ⟨_,old.1,(executes_append step _ _ _ _).mpr
      ⟨_,(Source153.offerIff n p t t _).mpr ⟨rfl,rfl⟩,Route153.flies t _⟩⟩

theorem fullPrefix (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (p : Prepare150.atPhase 0 (Trial152.sourceEnd n) 0) (t : Bool)
    (old : Complete C hr b (preword n t) (before n t)) :
    Complete C hr b (toReceiver n t t) (arrival t (before n t)) := by
  apply Trial152.appendPaid C hr b _ _ _ _ old
  · exact (executes_append step _ _ _ _).mpr
      ⟨_,(Source153.offerIff n p t t _).mpr ⟨rfl,rfl⟩,Route153.flies t _⟩
  · simpa only [charge_append,Route153.cost,Finset.union_empty] using Source153.cost t
  · exact Route153.task C hr t _ old.2.2.1

/-- Original paid service, the complete field-emitting histories, the positive
destination registration and the failed offer are all measured from one launch. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4,
      (∀ t k z, Executes step (toReceiver n t k) (launch b) z ↔
        k = t ∧ z = arrival k (before n t)) ∧
      (∀ t, Complete C hr b (toReceiver n t t) (arrival t (before n t))) ∧
      (∀ t, (arrival t (before n t)).1.1 (pairKey remote) = false) ∧
      (∀ t (m : Contact.Memory), runs (writer remote) ((arrival t (before n t)).1,m) ↔ t = false) ∧
      FarSignal152.Receipt C hr b ((toReceiver n false false).append listen) (remoteEnd (before n false)) ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,(toReceiver n true true).append listen⟩ := by
  obtain ⟨orig,n,hphase,served,_⟩ := Series150.named C hc hr b 0
  have ph := Trial152.sourcePhase n hphase
  have old (t : Bool) := (Signal152.carry C hr b n served t).1
  have full (t : Bool) := fullPrefix C hr b n ph t (old t)
  refine ⟨orig,Set.mem_singleton _,Anchored130.writerProtocol C hr remote,n,
    fun t k z => cutIff C hr b n ph t k (old t) z,full,?_,?_,?_,?_⟩
  · intro t
    exact Receiver153.fresh _ (FarSignal152.launchGrid n t) t
  · intro t m
    exact Receiver153.fixedMemory _ (FarSignal152.launchGrid n t) t m
  · exact Receiver153.registered C hr b _ _ (FarSignal152.launchGrid n false)
      (full false).1 (full false).2.2.2.1
  · rintro ⟨⟨z,go⟩,_⟩
    obtain ⟨s,prefixRun,suffixRun⟩ := (executes_append step _ _ _ _).mp go
    obtain rfl := Trial150.sameEnd prefixRun (full true).1
    exact Receiver153.darkStop _ (FarSignal152.launchGrid n true) z suffixRun

/-- Crossed controls: if a schedule is supplied without its source guard, the
receiver responds to that schedule regardless of which sender mark is present.
The actual two matched flights have the same whole book and the same eight raw
receiving gate forms before their common writer is offered. -/
theorem controls (n : Fin 4) :
    (∀ t k (m : Contact.Memory),
      runs (writer remote) ((arrival k (before n t)).1,m) ↔ k = false) ∧
    (arrival true (before n true)).1.1 = (arrival false (before n false)).1.1 ∧
    ∀ i : Fin 8, (arrival true (before n true)).2.2 (Timed150.j 1 i) =
      (arrival false (before n false)).2.2 (Timed150.j 1 i) := by
  refine ⟨fun t k m => Receiver153.fixedMemory _ (FarSignal152.launchGrid n t) k m,?_,?_⟩
  · rw [congrArg Prod.fst (Route153.kept true (before n true)),
        congrArg Prod.fst (Route153.kept false (before n false)),
        FarSignal152.launchGrid n true,FarSignal152.launchGrid n false]
  · intro i
    have same := FarSignal152.priorGates n i
    rw [FarCircuit152.rawTravel,FarCircuit152.rawTravel] at same
    rw [congrArg Prod.snd (Route153.kept true (before n true)),
        congrArg Prod.snd (Route153.kept false (before n false))]
    exact same

end Seeker.Trial153
