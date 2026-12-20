/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_the_original_receiver_restores_every_paid_future_while_the_context_hold_test_fails
title: The original receiver recovers every paid future while the raw reverse test fails
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: Both original B06 histories and all repetitions retain the whole bill and both held rings. All observable alternatives are protected, yet the exact K2 raw reverse requirement fails for one of the two indistinguishable implementations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_original_signs_reenter_through_a_profile_involution_without_a_raw_reverse

set_option autoImplicit false

namespace Seeker.Return304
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

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

theorem namedControl304 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
    charge (instruction wrapped) = ∅ ∧
    (∀ x, InClass C gTwo x ⟨gTwo,instruction wrapped⟩ ∧
      Return297.stillAlike (turn x) (advance false x) ∧ agrees (turn (turn x)) x) ∧
    (∀ x y, InClass C gTwo (turn x) = InClass C gTwo (turn y) ↔
      InClass C gTwo x = InClass C gTwo y) ∧
    IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (once false) (once false) ∧
    (∀ w : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g u j => j ∈ resource g u) step (instruction wrapped) w) ∧
    ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      ∀ k m : Nat, 2 ≤ k →
      let x := fun v => stopped n v k m
      let p := fun v => historyTo n v k m
      SignInputs.listed (x true) = SignInputs.listed (x false) ∧
      InClass C gTwo (turn (x true)) ≠ InClass C gTwo (turn (x false)) ∧
      (∀ v, Complete C hr b (p v) (x v) ∧
        (∀ j, HeldOnD signsAt
          (fun r y => ∀ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
            Reads gTwo r (Retarget.tasks C hr gTwo t).val →
            t.val (APFB01.physicalClass (InClass C gTwo) y) =
            t.val (APFB01.physicalClass (InClass C gTwo) (x v)))
          keys turn j (x v)) ∧
        (∀ t, Complete C hr b ((p v).append (visits t)) (turn^[t] (x v)) ∧
          ∀ i, held (context89 (turn^[t] (x v)).2 i)) ∧
        restored C hr b (p v) ((p v).append (visits 2)) (x v) (turn (turn (x v)))) ∧
      (∀ w : LocalWord, ¬ ∃ z : Bool → Room, ∀ v,
        Executes step w (stateAt (x v) recover) (z v) ∧
        InClass C gTwo (z v) = InClass C gTwo (x v)) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,start⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,turnCost,fun x => ⟨admitted C _ turnCost x,underSuffix x,agreeTurns x⟩,
    noMerging C,exchangeAdmitted C,neverRaw C,?_⟩
  intro b
  refine ⟨(start b).1,(start b).2,?_⟩
  intro k m hk x p
  obtain ⟨same,cut,_⟩ := originalCuts hc hr b h (start b).1 k m hk
  have diff := initialSeparation hc hr b h k m hk
  refine ⟨same,fun eq => diff ((noMerging C _ _).mp eq),?_,?_⟩
  · intro v
    obtain ⟨d,l,bothHeld,_⟩ := cut v
    refine ⟨d,reentersHere d (bothHeld 0),?_,restoreAt d (manyPaid d l 2) (agreeTurns _)⟩
    intro t
    refine ⟨manyPaid d l t,?_⟩
    intro i
    fin_cases i
    · exact (iterations (x v) t).2.2.2.2.2 (bothHeld 0)
    · change held (context89 (turn^[t] (x v)).2 1)
      rw [(iterations (x v) t).2.2.2.2.1]
      exact bothHeld 1
  · intro w
    exact noCommonUndo (x := x) (y := fun v => stateAt (x v) recover) diff
      (fun v => (settledReturn hc hr b h k m hk v).2.2.2.2.2) w

end Seeker.Return304
