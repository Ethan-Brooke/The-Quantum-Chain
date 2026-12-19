/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_no_earlier_record_can_separate_the_two_held_starts_under_the_original_persistence_rule
title: Which distinctions a previous record can protect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: With fixed grid, book, two drawn places, companion reading and first input, an earlier recorded task cannot discriminate the first eight gates. The argument applies to any task list satisfying the original narrow rule.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_erasers_fail_the_actual_reverse_condition_even_when_the_whole_bill_fits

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

theorem agreement {x y : Room}
    (grid : x.1 = y.1) (lx : ∀ i, value (x.2.1 i) = true)
    (ly : ∀ i, value (y.2.1 i) = true)
    (second : context89 x.2 1 = context89 y.2 1)
    (drive : (context89 x.2 0).1 = (context89 y.2 0).1) :
    agrees (stateAt x recover) (stateAt y recover) := by
  obtain ⟨_,gx,ox,rx,_⟩ := travel x recover
  obtain ⟨_,gy,oy,ry,_⟩ := travel y recover
  refine ⟨gx.trans (grid.trans gy.symm),?_,Profile186.cells _ _ ?_⟩
  · intro i
    rw [ox,oy,lx i,ly i]
  · intro i
    fin_cases i
    · exact (settled x).1.trans ((congrArg (fun a => fieldAt (target a)) drive).trans
        (settled y).1.symm)
    · exact rx.trans (second.trans ry.symm)

variable (D : (g : Ctx) → Set (APFB01.PhysicalState (InClass C g) → Bool))
    (sufficient : (g : Ctx) → Pr g → Set (Rec g) → APFB06.Task (InClass C g) (D g) → Prop)

theorem priorValue
    (law : APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration
      (cap C) D protocols keptFrag sufficient)
    (t : APFB06.Task (InClass C gTwo) (D gTwo)) {s x : Room} {w : LocalWord}
    (run : Executes step w s x)
    (seen : APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      D protocols sufficient gTwo (charge w) t) :
    t.val (APFB01.physicalClass (InClass C gTwo) x) =
      t.val (APFB01.physicalClass (InClass C gTwo) (stateAt x recover)) :=
  (law gTwo w (word recover) s x _ run (noneKept recover) (travel x recover).1 t seen).symm

theorem earlierRecord
    (law : APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration
      (cap C) D protocols keptFrag sufficient)
    (t : APFB06.Task (InClass C gTwo) (D gTwo))
    {s r x y : Room} {u w : LocalWord}
    (runX : Executes step u s x) (runY : Executes step w r y)
    (seenX : APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      D protocols sufficient gTwo (charge u) t)
    (seenY : APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      D protocols sufficient gTwo (charge w) t)
    (grid : x.1 = y.1) (lx : ∀ i, value (x.2.1 i) = true)
    (ly : ∀ i, value (y.2.1 i) = true)
    (second : context89 x.2 1 = context89 y.2 1)
    (drive : (context89 x.2 0).1 = (context89 y.2 0).1) :
    t.val (APFB01.physicalClass (InClass C gTwo) x) =
      t.val (APFB01.physicalClass (InClass C gTwo) y) := by
  have eq : APFB01.physicalClass (InClass C gTwo) (stateAt x recover) =
      APFB01.physicalClass (InClass C gTwo) (stateAt y recover) :=
    Quot.sound (agree_gives_same_profile C _ _ (agreement grid lx ly second drive))
  exact (priorValue D sufficient law t runX seenX).trans
    ((congrArg t.val eq).trans (priorValue D sufficient law t runY seenY).symm)

/-- Only the two held, completed inputs are constrained. What the candidate
reads during the disturbance, or even at the common end, is left free. -/
theorem noTwoPointRecord (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k)
    (law : APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration
      (cap C) D protocols keptFrag sufficient)
    (t : APFB06.Task (InClass C gTwo) (D gTwo))
    (fit : ∀ v, t.val (APFB01.physicalClass (InClass C gTwo) (stopped n v k m)) = v) :
    ¬ APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      D protocols sufficient gTwo keys t := by
  intro kept
  obtain ⟨_,_,dx,lx,_,_,ix,_,_,_,gx,_,rx⟩ := capture hc hr b h true k m hk
  obtain ⟨_,_,dy,ly,_,_,iy,_,_,_,gy,_,ry⟩ := capture hc hr b h false k m hk
  have e := earlierRecord D sufficient law t dy.1 dx.1
    (by rw [dy.2.2.2.1]; exact kept) (by rw [dx.2.2.2.1]; exact kept)
    (gy.trans gx.symm) ly lx (ry.trans rx.symm) (iy.trans ix.symm)
  exact Bool.false_ne_true ((fit false).symm.trans (e.trans (fit true)))

end Seeker.Recovery302
