/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_both_wires_are_the_same_pair_of_knocks_on_every_settled_ring
title: The two full ring actions agree on all settled states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: The complete settled state turns two phases. Repeating either physical word restores the original B01 profile on the settled domain. The exchange also has a literal admitted reverse on every raw room.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_turns_execute_without_touching_a_listed_record

set_option autoImplicit false

namespace Seeker.Reentry303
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

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

variable {C : NNReal} {n : Fin 4}

theorem half (d : Bool) (i : Fin 4) :
    image d (fieldAt i) = fieldAt (i + 2) := by
  cases d <;> fin_cases i <;> exact Prod.ext rfl (funext (by decide +kernel))

theorem heldPhase (x : Reading) : held x ↔ ∃ i, x = fieldAt i := by
  rw [held,Interface149.eightAll]
  constructor
  · rintro ⟨i,u,v⟩
    exact ⟨i,Prod.ext u.symm v.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl,rfl⟩

theorem sameHeld (s : Room) (h : held (context89 s.2 0)) :
    agrees (advance true s) (advance false s) := by
  obtain ⟨i,e⟩ := (heldPhase _).mp h
  obtain ⟨_,g,l,r,f⟩ := effects true s
  obtain ⟨_,g',l',r',f'⟩ := effects false s
  refine ⟨g.trans g'.symm,fun j => by rw [l,l'],Profile186.cells _ _ ?_⟩
  intro j
  fin_cases j
  · change context89 (advance true s).2 0 = context89 (advance false s).2 0
    rw [f,f',e,half,half]
  · exact r.trans r'.symm

theorem settledPair (d : Bool) (s : Room) (h : held (context89 s.2 0)) :
    held (context89 (advance d s).2 0) ∧ agrees (advance d (advance d s)) s := by
  obtain ⟨i,e⟩ := (heldPhase _).mp h
  obtain ⟨_,g,l,r,f⟩ := effects d s
  obtain ⟨_,g',l',r',f'⟩ := effects d (advance d s)
  rw [e,half] at f
  refine ⟨(heldPhase _).mpr ⟨i+2,f⟩,g'.trans g,fun j => by rw [l',l],Profile186.cells _ _ ?_⟩
  intro j
  fin_cases j
  · change context89 (advance d (advance d s)).2 0 = context89 s.2 0
    rw [f',f,half,e,show i + 2 + 2 = i by fin_cases i <;> rfl]
  · exact r'.trans r

theorem exchangeAdmitted (C : NNReal) :
    APFPaper5.K2.IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (once false) (once false) := by
  have allRuns : APFPaper5.K2.ExecutesAs step (once false) (advance false) := by
    intro x y
    constructor
    · rintro ⟨z,⟨_,rfl⟩,rfl⟩
      rfl
    · rintro rfl
      exact (effects false x).1
  refine ⟨?_,?_,advance false,advance false,allRuns,allRuns,reverseRaw,reverseRaw⟩
  · intro x
    refine ⟨⟨_,(effects false x).1⟩,?_⟩
    change calibration gTwo (charge (once false)) ≤ _
    rw [free]
    simp [calibration]
  · intro j
    change j ∉ charge (once false)
    rw [free]
    simp

end Seeker.Reentry303
