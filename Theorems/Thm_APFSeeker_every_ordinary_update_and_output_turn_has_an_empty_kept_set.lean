/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_every_ordinary_update_and_output_turn_has_an_empty_kept_set
title: The native words for ordinary updates and turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: Every such word runs, preserves the other ring, the grid, the book and both listed forms, and has an empty kept set.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneFixedRecoveryWordForEitherDrive

set_option autoImplicit false

namespace Seeker.Recovery302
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

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

variable {C : NNReal} {n : Fin 4}

theorem noneKept (cs : List Bool) : charge (word cs) = ∅ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [word,charge_append,ih,Finset.union_empty]
    change keptFrag _ _ _ (contact c) ∪ ∅ = _
    rw [Finset.union_empty]
    cases c
    · exact Split150.keptTick 0
    · exact turnKeys

theorem oneContact (s : Room) (c : Bool) :
    let z := act (contact c) s
    let x := context89 s.2 0
    Executes step (Word.single (contact c)) s z ∧ z.1 = s.1 ∧ z.2.1 = s.2.1 ∧
    context89 z.2 1 = context89 s.2 1 ∧ context89 z.2 0 = (x.1,evolve x.1 x.2 c) := by
  cases c
  · obtain ⟨go,_,g,l,r,t⟩ := onePulse s false
    exact ⟨go,g,l,r,t⟩
  · obtain ⟨go,_,g,l,r⟩ := turnWord s
    exact ⟨go,g,l,r,turnFirst s⟩

theorem travel (s : Room) (cs : List Bool) :
    let z := stateAt s cs
    let x := context89 s.2 0
    Executes step (word cs) s z ∧ z.1 = s.1 ∧ z.2.1 = s.2.1 ∧
    context89 z.2 1 = context89 s.2 1 ∧ context89 z.2 0 = (x.1,course x.1 x.2 cs) := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨go,g,l,r,t⟩ := oneContact s c
    obtain ⟨go',g',l',r',t'⟩ := ih (act (contact c) s)
    rw [t] at t'
    exact ⟨(executes_append step (.single (contact c)) (word cs) _ _).mpr ⟨_,go,go'⟩,
      g'.trans g,l'.trans l,r'.trans r,t'⟩

theorem continuation (hr : Respects C) (b : Bool) (p : LocalWord) (s : Room)
    (done : Complete C hr b p s) (lit : ∀ i, value (s.2.1 i) = true) (cs : List Bool) :
    Complete C hr b (p.append (word cs)) (stateAt s cs) := by
  obtain ⟨go,g,l,_,_⟩ := travel s cs
  have right : ∀ i, value ((stateAt s cs).2.1 i) = true :=
    fun i => (congrArg value (congrFun l i)).trans (lit i)
  exact Time185.addRun C hr b _ _ _ _ done go (by rw [noneKept]; exact Finset.empty_subset _)
    (Series150.keepsTask C hr s _ g right done.2.2.1)

end Seeker.Recovery302
