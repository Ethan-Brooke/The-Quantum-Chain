/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_reentry_of_the_signs_and_reversal_on_the_original_three_address_trial
title: Re-entry and reversal at the receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: One calibration works for both launches. Two full histories differ by a native update. They retain the actual task, execution and whole bill across all repetitions. The turns have different reverse conditions.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_on_the_settled_sector_two_crossings_of_both_signs_force_the_whole_continuation_profile_back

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

theorem mergedFutures (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let w := fun v => (prefixAt n (cutAt v)).append (once true)
    ∀ {g : Ctx} (q : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(w true).append q⟩ ↔
      InClass C gTwo (launch b) ⟨g,(w false).append q⟩ := by
  intro w g q
  let x := fun v => room n (cutAt v)
  have full (v : Bool) : Complete C hr b (w v) (advance true (x v)) := by
    obtain ⟨d,l,_⟩ := physical hc hr b h (cutAt v)
    obtain ⟨run,G,L,_⟩ := effects true (x v)
    exact Time185.addRun C hr b _ _ _ _ d run (by rw [free]; exact Finset.empty_subset _)
      (Series150.keepsTask C hr _ _ G (by rw [L]; exact l) d.2.2.1)
  rw [(full true).2.2.2.2.2 q,(full false).2.2.2.2.2 q]
  exact and_congr (Return297.moves q (oldInputs hc hr b h).2.2.2).2 Iff.rfl

theorem named303 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
    IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (once false) (once false) ∧
    (∀ d, charge (once d) = ∅) ∧
    ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      let x := fun v => room n (cutAt v)
      let p := fun v => prefixAt n (cutAt v)
      InClass C gTwo (x true) ≠ InClass C gTwo (x false) ∧
      (∀ v, Complete C hr b (p v) (x v) ∧
        (held (context89 (x v).2 0) ↔ v = false) ∧
        (∀ d k, Complete C hr b ((p v).append (times d k)) ((advance d)^[k] (x v))) ∧
        (∀ j, HeldOnD signsAt
          (fun r y => ∀ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
             Reads gTwo r (Retarget.tasks C hr gTwo t).val →
             t.val (APFB01.physicalClass (InClass C gTwo) y) =
             t.val (APFB01.physicalClass (InClass C gTwo) (x v)))
          keys (advance true) j (x v)) ∧
        context89 (advance true (x v)).2 0 = fieldAt 0) ∧
      agrees (advance true (x true)) (advance true (x false)) ∧
      (∀ {g : Ctx} (q : Word Fr gTwo g),
         InClass C gTwo (launch b) ⟨g,((p true).append (once true)).append q⟩ ↔
         InClass C gTwo (launch b) ⟨g,((p false).append (once true)).append q⟩) ∧
      (∀ q : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g w j => j ∈ resource g w) step (once true) q) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,base⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,exchangeAdmitted C,free,?_⟩
  intro b
  refine ⟨(base b).1,(base b).2,?_⟩
  intro x p
  obtain ⟨sep,atStart,atEnd,same⟩ := oldInputs hc hr b h
  refine ⟨sep,?_,same,fun q => mergedFutures hc hr b h q,fun q => (noUndo hc hr b h q).2⟩
  intro v
  obtain ⟨d,l,_⟩ := physical hc hr b h (cutAt v)
  exact ⟨d,atStart v,fun i k => (paid hr b _ _ d l i k).1,
    exactTrace hr b _ _ d,atEnd v⟩

end Seeker.Reentry303
