/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_at_the_two_original_settled_cuts_a_held_difference_is_equivalent_to_one_admitted_return
title: The no-merger test is exact on the two original held cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: A common executed empty-key interval may use either ring. With grid and book restored, lit places and two settled ends, one surviving sign difference is necessary and sufficient for a fixed native return. The whole original service and every paid future are included.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_held_outputs_at_either_place_detect_exactly_the_paid_distinctions_at_a_settled_cut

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

/-- The forward interval is arbitrary. Its internal cuts need not be held.
The changed forms, if any, need only leave both listed values true. -/
theorem named304 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
    ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      ∀ k m : Nat, 2 ≤ k →
      let x := fun v => stopped n v k m
      let p := fun v => historyTo n v k m
      SignInputs.listed (x true) = SignInputs.listed (x false) ∧
      (∀ v, Complete C hr b (p v) (x v) ∧ litAt (x v) ∧
        (∀ i, held (context89 (x v).2 i)) ∧
        signsAt false (x v) = v ∧ signsAt true (x v) = !v) ∧
      InClass C gTwo (x true) ≠ InClass C gTwo (x false) ∧
      ∀ (w : LocalWord) (y : Bool → Room), charge w = ∅ →
        (∀ v, Executes step w (x v) (y v)) →
        (∀ v, (y v).1 = (x v).1) → (∀ v, litAt (y v)) →
        let q := fun v => (p v).append w
        (∀ v, Complete C hr b (q v) (y v)) ∧
        (InClass C gTwo (y false) ≠ InClass C gTwo (y true) ↔
          commonReturn C hr b p q x y) ∧
        ((∀ v i, held (context89 (y v).2 i)) →
          ((∃ i : Fin 2, ∃ j : Fin 8, (j = 3 ∨ j = 7) ∧
            (context89 (y false).2 i).2 j ≠ (context89 (y true).2 i).2 j) ↔
            commonReturn C hr b p q x y)) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,start⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,?_⟩
  intro b
  refine ⟨(start b).1,(start b).2,?_⟩
  intro k m hk x p
  obtain ⟨records,cuts,sep⟩ := originalCuts hc hr b h (start b).1 k m hk
  refine ⟨records,?_,initialSeparation hc hr b h k m hk,?_⟩
  · intro v
    obtain ⟨d,l,a,s,t,_⟩ := cuts v
    exact ⟨d,l,a,s,t⟩
  intro w y fee runs frame lit q
  have done (v : Bool) : Complete C hr b (q v) (y v) :=
    Time185.addRun C hr b _ _ _ _ (cuts v).1 (runs v)
      (by rw [fee]; exact Finset.empty_subset _)
      (Series150.keepsTask C hr _ _ (frame v) (lit v) (cuts v).1.2.2.1)
  have fixed (i j : Bool) : (x i).1 = (x j).1 :=
    (cuts i).2.2.2.2.2.trans (cuts j).2.2.2.2.2.symm
  have back := familyIff (x := x) (p := p) (fun i => (cuts i).1) done fixed
    (fun i => (cuts i).2.1) lit frame sep
  rw [Bool.injective_iff] at back
  refine ⟨done,back,?_⟩
  intro ends
  have grid := (frame false).trans ((fixed false true).trans (frame true).symm)
  exact (atSettled (done false) (done true) grid (lit false) (lit true)
    (ends false) (ends true)).symm.trans back

end Seeker.Return304
