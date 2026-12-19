/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_the_original_third_and_fourth_updates_can_agree_after_one_turn_with_no_possible_common_undo
title: Two physical cuts collide under a turn of both signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: At the third and fourth updates the original profiles differ. One start is unsettled. The sign wire leaves the same profile from both, defeating any common undo.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_original_signs_reenter_with_the_actual_three_keys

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

theorem circuitTurn (v : Bool) :
    image true (circuit (cutAt v)) = fieldAt 0 ∧
    (circuit (cutAt v)).2 1 = v ∧ (held (circuit (cutAt v)) ↔ v = false) := by
  refine ⟨?_,(sourceBit v).2.1,?_⟩
  · rw [arrival]
    cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
  · rw [arrival]
    cases v
    · exact iff_of_true (funext (by decide +kernel)) rfl
    · exact iff_of_false (fun e => Bool.false_ne_true (congrFun e 1)) (by decide)

theorem oldInputs (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let x := fun v => room n (cutAt v)
    InClass C gTwo (x true) ≠ InClass C gTwo (x false) ∧
    (∀ v, held (context89 (x v).2 0) ↔ v = false) ∧
    (∀ v, context89 (advance true (x v)).2 0 = fieldAt 0) ∧
    agrees (advance true (x true)) (advance true (x false)) := by
  intro x
  have atCut (v : Bool) : context89 (x v).2 0 = circuit (cutAt v) :=
    (physical hc hr b h (cutAt v)).2.2.1
  have newPhase (v : Bool) : context89 (advance true (x v)).2 0 = fieldAt 0 := by
    rw [(effects true (x v)).2.2.2.2,atCut]
    exact (circuitTurn v).1
  refine ⟨?_,fun v => by rw [atCut]; exact (circuitTurn v).2.2,newPhase,?_⟩
  · obtain ⟨F,get⟩ := physicalGate C hc hr 1
    have bit (v : Bool) : F (APFB01.physicalClass (InClass C gTwo) (x v)) = v := by
      rw [(get _).1, Timed150.rawGate, atCut]
      exact (sourceBit v).2.1
    intro e
    have same : APFB01.physicalClass (InClass C gTwo) (x true) =
        APFB01.physicalClass (InClass C gTwo) (x false) := Quot.sound e
    exact Bool.false_ne_true ((bit false).symm.trans ((congrArg F same.symm).trans (bit true)))
  · obtain ⟨⟨g,l,r⟩,_⟩ := compareCuts hc hr b h (cutAt true) (cutAt false)
    obtain ⟨_,g1,l1,r1,_⟩ := effects true (x true)
    obtain ⟨_,g2,l2,r2,_⟩ := effects true (x false)
    refine ⟨g1.trans (g.trans g2.symm),?_,Profile186.cells _ _ ?_⟩
    · exact fun i => congrArg value (congrFun (l1.trans (l.trans l2.symm)) i)
    · intro i
      fin_cases i
      · exact (newPhase true).trans (newPhase false).symm
      · exact r1.trans (r.trans r2.symm)

theorem noUndo (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) (q : LocalWord) :
    let x := fun v => room n (cutAt v)
    let y := fun v => advance true (x v)
    (¬ ∃ z : Bool → Room, ∀ v, Executes step q (y v) (z v) ∧
      InClass C gTwo (z v) = InClass C gTwo (x v)) ∧
    ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (once true) q := by
  intro x y
  obtain ⟨sep,_,_,a⟩ := oldInputs hc hr b h
  have eq (v : Bool) : agrees (y v) (y false) := by
    cases v
    · exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
    · exact a
  exact ⟨noCommonUndo (x := x) (y := y) sep eq q,
    noInverse (x := x) (y := y) sep eq (fun v => (effects true (x v)).1) q⟩

end Seeker.Reentry303
