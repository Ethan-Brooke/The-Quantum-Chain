/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_one_surviving_sign_selects_exactly_the_original_intervals_represented_by_two_physical_holds
title: One surviving sign characterizes the reversible intervals on the original pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: At the original settled pair, with fixed grid and book and both listed places drawn, a difference of any output sign is equivalent to two native profile holds reproducing the action in both directions. Both histories retain the full task and spent union.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_entire_original_eraser_finishes_held_but_no_reversible_word_can_fit_its_two_answers

set_option autoImplicit false

namespace Seeker.Physical305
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

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


theorem named305 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
    holdsOnOriginal hr (instruction wrapped) ∧
    reversesOnOriginal C (instruction wrapped) (instruction wrapped) ∧
    (∀ r : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St)
      (InClass C) keeps step (instruction wrapped) r) ∧
    ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      (∀ r, ¬ reversesOnOriginal C (once true) r) ∧
      ∀ k m : Nat, 2 ≤ k →
      let x := fun v => stopped n v k m
      let p := fun v => historyTo n v k m
      SignInputs.listed (x true) = SignInputs.listed (x false) ∧
      (∀ v, Complete C hr b (p v) (x v) ∧ litAt (x v) ∧
        (∀ i, held (context89 (x v).2 i)) ∧
        signsAt false (x v) = v ∧ signsAt true (x v) = !v) ∧
      project C (x true) ≠ project C (x false) ∧
      (∀ r, ¬ reversesOnOriginal C (word recover) r) ∧
      ∀ (w : LocalWord) (y : Bool → Room), charge w = ∅ →
        (∀ v, Executes step w (x v) (y v)) →
        (∀ v, (y v).1 = (x v).1) → (∀ v, litAt (y v)) →
        let q := fun v => (p v).append w
        (∀ v, Complete C hr b (q v) (y v)) ∧
        (project C (y false) ≠ project C (y true) ↔ pairFor hr b p q x y) ∧
        ((∀ v i, held (context89 (y v).2 i)) →
          ((∃ i : Fin 2, ∃ j : Fin 8, (j = 3 ∨ j = 7) ∧
            (context89 (y false).2 i).2 j ≠ (context89 (y true).2 i).2 j) ↔
            pairFor hr b p q x y)) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,start⟩ := Timing299.start C hc hr
  obtain ⟨_,hold,_,back,_,_,raw⟩ := exchanges hr
  refine ⟨hr,n,h,hold,back,raw,?_⟩
  intro b
  obtain ⟨_,_,_,redraw,_⟩ := redrawBoundary hc hr b h
  refine ⟨(start b).1,(start b).2,redraw,?_⟩
  intro k m hk x p
  obtain ⟨records,cuts,sep⟩ := originalCuts hc hr b h (start b).1 k m hk
  obtain ⟨_,_,_,apart,_,_,_,erase,_⟩ := eraserBoundary hc hr b h (start b).1 k m hk
  refine ⟨records,?_,apart,erase,?_⟩
  · intro v
    obtain ⟨d,l,a,s,t,_⟩ := cuts v
    exact ⟨d,l,a,s,t⟩
  intro w y fee runs frame lit q
  have fixed (i j : Bool) : (x i).1 = (x j).1 :=
    (cuts i).2.2.2.2.2.trans (cuts j).2.2.2.2.2.symm
  obtain ⟨done,law⟩ := intervalIff (x := x) (p := p) (fun i => (cuts i).1) fixed
    (fun i => (cuts i).2.1) lit frame w fee runs
  have criterion : InClass C gTwo (y false) ≠ InClass C gTwo (y true) ↔
      pairFor hr b p q x y := by
    refine ⟨fun diff => law.mp ?_,fun pair eq => Bool.false_ne_true
      (sep ((pairOnlyIf pair false true).mpr eq))⟩
    have inj : Function.Injective (fun v => InClass C gTwo (y v)) :=
      Bool.injective_iff.mpr diff
    intro i j no eq
    exact no (congrArg (fun v => InClass C gTwo (x v)) (inj eq))
  refine ⟨done,(not_congr sameObject).trans criterion,?_⟩
  intro ends
  have grid := (frame false).trans ((fixed false true).trans (frame true).symm)
  exact (atSettled (done false) (done true) grid (lit false) (lit true)
    (ends false) (ends true)).symm.trans criterion

end Seeker.Physical305
