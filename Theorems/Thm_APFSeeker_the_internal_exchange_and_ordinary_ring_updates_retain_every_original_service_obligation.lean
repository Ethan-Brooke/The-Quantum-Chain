/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_the_internal_exchange_and_ordinary_ring_updates_retain_every_original_service_obligation
title: The exchange acts inside the first ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: Each command runs on the same room and keeps the original budget. Every finite prefix of such commands can follow a completed service.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheInternalExchangeAndReturnToTheHeldSigns

set_option autoImplicit false

namespace Seeker.Latch301
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

variable {C : NNReal} {n : Fin 4}

theorem onePulse (s : Room) (c : Bool) :
    let z := act (pulse c) s
    Executes step (Word.single (pulse c)) s z ∧ charge (Word.single (pulse c)) ⊆ keys ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
    context89 z.2 0 = transition (context89 s.2 0) c := by
  have cost : charge (Word.single (pulse c)) ⊆ keys := by
    change keptFrag _ _ _ (pulse c) ∪ ∅ ⊆ _
    rw [Finset.union_empty]
    cases c
    · exact Dispatch.wireCost (Split150.ringWire 0)
    · exact Dispatch.wireCost interior
  cases c
  · obtain ⟨_,_,g,l,r⟩ := perform s 0
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,cost,g,l,r,Split150.tickReading 0 s⟩
  · refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,cost,rfl,?_,?_,?_⟩
    · funext i
      fin_cases i <;> rfl
    · refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl
    · refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> rfl

theorem execute (s : Room) (cs : List Bool) :
    let z := progress s cs
    Executes step (sequenceWord cs) s z ∧ charge (sequenceWord cs) ⊆ keys ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
    context89 z.2 0 = trajectory (context89 s.2 0) cs := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,Finset.empty_subset _,rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨go,pay,g,l,r,a⟩ := onePulse s c
    obtain ⟨go',pay',g',l',r',a'⟩ := ih (act (pulse c) s)
    rw [a] at a'
    refine ⟨(executes_append step (.single (pulse c)) (sequenceWord cs) _ _).mpr
      ⟨_,go,go'⟩,?_,g'.trans g,l'.trans l,r'.trans r,a'⟩
    rw [sequenceWord,charge_append]
    exact Finset.union_subset pay pay'

theorem appendAt (hr : Respects C) (b : Bool) (p : LocalWord) (s : Room)
    (done : Complete C hr b p s) (lit : ∀ i, value (s.2.1 i) = true) (cs : List Bool) :
    Complete C hr b (p.append (sequenceWord cs)) (progress s cs) := by
  obtain ⟨go,pay,g,l,_,_⟩ := execute s cs
  have both : ∀ i, value ((progress s cs).2.1 i) = true :=
    fun i => (congrArg value (congrFun l i)).trans (lit i)
  exact Time185.addRun C hr b p _ s _ done go pay
    (Series150.keepsTask C hr s _ g both done.2.2.1)

end Seeker.Latch301
