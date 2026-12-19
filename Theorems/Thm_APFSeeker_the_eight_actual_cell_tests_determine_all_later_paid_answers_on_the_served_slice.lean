/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_the_eight_actual_cell_tests_determine_all_later_paid_answers_on_the_served_slice
title: The eight actual cell tests determine all later paid answers on the served slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: On the original three-command slice, the eight individual gate values characterize both profiles. Each gate test is available with the prefix fully charged. Equal values also suffice for every later context and tree.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_whole_B06_trial_reaches_the_cuts_and_admits_the_sign_test_at_three_keys

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

variable {C : NNReal} {n : Fin 4}

theorem withSpent {x y : Room} (e : InClass C gTwo x = InClass C gTwo y) :
    Cells151.residual C x = Cells151.residual C y := by
  funext u
  apply propext
  have small : calibration gTwo (charge u.2) ≤ calibration gTwo (keys ∪ charge u.2) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
  have test := congrFun e u
  constructor
  · rintro ⟨ex,fit⟩
    exact ⟨(test.mp ⟨ex,small.trans fit⟩).1,fit⟩
  · rintro ⟨ex,fit⟩
    exact ⟨(test.mpr ⟨ex,small.trans fit⟩).1,fit⟩

theorem paidGate (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u : Script) (i : Fin 8) :
    let x := room n u
    let w := (prefixAt n u).append (Cells151.readCell (.inr (Timed150.j 0 i)))
    let ok := (context89 x.2 0).2 i = true
    (Cells151.residual C x ⟨gTwo,Cells151.readCell (.inr (Timed150.j 0 i))⟩ ↔ ok) ∧
    (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ ok) ∧
    (ok → Complete C hr b w x) ∧ charge w = keys := by
  have d := (physical hc hr b h u).1
  have q := Cells151.completeRead C hr b _ _ d (.inr (Timed150.j 0 i))
  have e : Cells151.bit (room n u) (.inr (Timed150.j 0 i)) =
      (context89 (room n u).2 0).2 i := Timed150.rawGate 0 i _
  rw [e] at q
  exact ⟨(d.2.2.2.2.2 _).symm.trans q.1,q⟩

theorem finish (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script) (same : (context89 (room n u).2 0).2 = (context89 (room n v).2 0).2) :
    closed C hr b n u v := by
  obtain ⟨a,l,p,_,_,_⟩ := physical hc hr b h u
  obtain ⟨d,r,q,_,_,_⟩ := physical hc hr b h v
  obtain ⟨g,_,other⟩ := (compareCuts hc hr b h u v).1
  have e : agrees (room n u) (room n v) := by
    refine ⟨g,fun i => (l i).trans (r i).symm,Profile186.cells _ _ ?_⟩
    intro k
    fin_cases k
    · exact Prod.ext ((congrArg Prod.fst p).trans (congrArg Prod.fst q).symm) same
    · exact other
  have exactProfile := agree_gives_same_profile C _ _ e
  refine ⟨a,d,e,Return297.stable e,exactProfile,withSpent exactProfile,?_⟩
  intro k w
  rw [a.2.2.2.2.2 w,d.2.2.2.2.2 w]
  exact and_congr (Return297.moves w e).2 Iff.rfl

/-- Each of eight separate questions is a physical word. No
    simultaneous log of their answers is part of the state. -/
theorem exactTests (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script) :
    let x := room n u
    let y := room n v
    (Cells151.residual C x = Cells151.residual C y ↔
      (context89 x.2 0).2 = (context89 y.2 0).2) ∧
    (InClass C gTwo x = InClass C gTwo y ↔
      (context89 x.2 0).2 = (context89 y.2 0).2) := by
  have back : Cells151.residual C (room n u) = Cells151.residual C (room n v) →
      (context89 (room n u).2 0).2 = (context89 (room n v).2 0).2 := by
    intro same
    funext i
    have p := (paidGate hc hr b h u i).1
    rw [same] at p
    exact Bool.eq_iff_iff.mpr (p.symm.trans (paidGate hc hr b h v i).1)
  exact ⟨⟨back,fun e => (finish hc hr b h u v e).2.2.2.2.2.1⟩,
    ⟨fun e => back (withSpent e),fun e => (finish hc hr b h u v e).2.2.2.2.1⟩⟩

end Seeker.Timing299
