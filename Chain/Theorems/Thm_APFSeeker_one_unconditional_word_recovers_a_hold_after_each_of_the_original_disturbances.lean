/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_one_unconditional_word_recovers_a_hold_after_each_of_the_original_disturbances
title: The price of the old eraser and the domain of its disturbances
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: The high-input part keeps the old first-place key. Every finite script after the captured cut still has the full service and a low input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_ordinary_update_and_output_turn_has_an_empty_kept_set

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

theorem highKey : charge (command 1) = {inrE gTwo 0} := by
  change charge ((Arity187.move false).append (.single (Split150.feedback 0))) = _
  rw [charge_append]
  change (keptFrag gTwo gTwo gTwo (Split150.feedback 0) ∪
    (keptFrag gTwo gTwo gTwo (tick 0) ∪ ∅)) ∪
    (keptFrag gTwo gTwo gTwo (Split150.feedback 0) ∪ ∅) = _
  rw [Split150.keptFeedback,Split150.keptTick]
  simp
  rfl

theorem scriptKeys (u : Script) :
    charge (commands u) = if (1 : Fin 3) ∈ u then {inrE gTwo 0} else ∅ := by
  have t : charge (command 2) = ∅ := by
    change keptFrag gTwo gTwo gTwo turn ∪ ∅ = ∅
    rw [turnKeys,Finset.empty_union]
  induction u with
  | nil =>
    rw [if_neg (by simp : ¬ (1 : Fin 3) ∈ ([] : Script))]
    rfl
  | cons c u ih =>
    rw [commands,charge_append,ih]
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by revert c; decide) with rfl|rfl|rfl
    · rw [lowEmpty,Finset.empty_union]
      simp
    · rw [highKey]
      by_cases h : (1 : Fin 3) ∈ u <;> simp [h]
    · rw [t,Finset.empty_union]
      simp

theorem oldKey : charge (commands erase301) = {inrE gTwo 0} := by
  rw [scriptKeys,if_pos (by decide : (1 : Fin 3) ∈ erase301)]

theorem oldNotFree : ¬ KeepsNoRecord (Record := Rec) (Frag := Fr)
    (fun g w k => k ∈ resource g w) (commands erase301) := by
  intro h
  have emp : charge (commands erase301) = ∅ := Finset.eq_empty_of_forall_notMem h
  rw [oldKey] at emp
  exact Finset.singleton_ne_empty _ emp

theorem disturbed (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (v : Bool) (u : Script) :
    let z := result (stopped n v k m) u
    let s := reached 0 n.val home
    Complete C hr b ((historyTo n v k m).append (commands u)) z ∧
    (∀ i, value (z.2.1 i) = true) ∧ context89 z.2 0 = (false,run (eight (pole v)) u) ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 := by
  obtain ⟨_,_,d,l,p,_,_,_,_,_,g,o,r⟩ := capture hc hr b h v k m hk
  have low : context89 (stopped n v k m).2 0 = (false,eight (pole v)) := by
    rw [show context89 (stopped n v k m).2 0 = fieldAt (pole v) from p]
    exact Prod.ext (signs v).2.1 rfl
  obtain ⟨ok,lit,z,g',o',r'⟩ := Origin188.extend C hr b _ _ _ u d l low
  exact ⟨ok,lit,z,g'.trans g,o'.trans o,r'.trans r⟩

end Seeker.Recovery302
