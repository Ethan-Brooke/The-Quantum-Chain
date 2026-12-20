/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_the_entire_original_eraser_finishes_held_but_no_reversible_word_can_fit_its_two_answers
title: The full erasing interval fails at the original settled cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: The two settled alternatives merge on all physical profiles after the given interval. Even a different word agreeing on these two histories cannot supply a reverse. No choice of charge or admission revision is made.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_free_held_interval_has_a_pair_of_original_holds_exactly_when_it_loses_no_held_difference
import Theorems.Thm_APFSeeker_the_redraw_has_the_exchange_action_on_every_settled_ring_but_no_reversible_action_on_all_profiles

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


theorem eraserBoundary (hc : 1 ≤ C) (hr : Respects C) (b : Bool) {n : Fin 4}
    (h : ready n) (origin : HeldGrid138.OriginalRun C hr b 0) (k m : Nat) (hk : 2 ≤ k) :
    let x := fun v => stopped n v k m
    let p := fun v => historyTo n v k m
    let y := fun v => stateAt (x v) recover
    let q := fun v => (p v).append (word recover)
    charge (word recover) = ∅ ∧ SignInputs.listed (x true) = SignInputs.listed (x false) ∧
    (∀ v, Complete C hr b (p v) (x v) ∧ (∀ i, held (context89 (x v).2 i)) ∧
      Executes step (word recover) (x v) (y v) ∧ Complete C hr b (q v) (y v) ∧
      (∀ i, held (context89 (y v).2 i)) ∧ (y v).1 = (x v).1 ∧ litAt (y v)) ∧
    project C (x true) ≠ project C (x false) ∧ project C (y true) = project C (y false) ∧
    (∀ {g : Ctx} (s : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(q true).append s⟩ ↔
      InClass C gTwo (launch b) ⟨g,(q false).append s⟩) ∧
    ¬ pairFor hr b p q x y ∧ (∀ r, ¬ reversesOnOriginal C (word recover) r) ∧
    ∀ a r, (∀ v, Executes (imageStep C) a (project C (x v)) (project C (y v))) →
      ¬ reversesOnOriginal C a r := by
  intro x p y q
  obtain ⟨list,cuts,_⟩ := originalCuts hc hr b h origin k m hk
  have sep := initialSeparation hc hr b h k m hk
  obtain ⟨eq,tail⟩ := sameEnd hc hr b h k m hk
  refine ⟨noneKept recover,list,?_,mt sameObject.mp sep,sameObject.mpr eq,tail,
    fun a => sep ((pairOnlyIf a true false).mpr eq),
    noRepresentative (x := x) (y := y) (w := word recover) sep eq
     (fun v => (travel (x v) recover).1)⟩
  intro v
  obtain ⟨_,lit,hx,_⟩ := cuts v
  obtain ⟨d,runs,e,first,_⟩ := settledReturn hc hr b h k m hk v
  obtain ⟨_,grid,l,snd,_⟩ := travel (x v) recover
  refine ⟨d,hx,runs,e,?_,grid,?_⟩
  · intro i
    fin_cases i
    · exact first
    · change held (context89 (stateAt (x v) recover).2 1)
      rw [snd]
      exact hx 1
  · exact fun i => (congrArg value (congrFun l i)).trans (lit i)

end Seeker.Physical305
