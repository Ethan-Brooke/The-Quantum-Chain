/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_one_original_history_checks_both_settled_signs_and_both_values_of_the_changing_gate
title: One original history checks both settled signs and both values of the changing gate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: A single fixed serial history with four successful calibrated reads, matched control and arbitrary typed suffixes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_gate_is_a_fact_of_the_continuation_profile_but_cannot_be_an_earlier_record

set_option autoImplicit false

namespace Seeker.Record300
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

variable {C : NNReal} {n : Fin 4}

open APFPaper5.K1.SideAndRing (held)

theorem signThree (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let a := room n []
    let y := room n (returning 4)
    let j := Timed150.j 0 3
    value (a.2.2 j) = true ∧ value (y.2.2 j) = false := by
  intro a y j
  change value (a.2.2 (Timed150.j 0 3)) = true ∧ value (y.2.2 (Timed150.j 0 3)) = false
  rw [Timed150.rawGate,Timed150.rawGate]
  unfold a y
  rw [(physical hc hr b h []).2.2.1,(physical hc hr b h (returning 4)).2.2.1,codes.2.2.1]
  decide +kernel

/-- The two tests at rest and the two on the change really compose.
    No branch is selected by observing whether a different offer failed. -/
theorem fourReads (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let a := room n []
    let x := room n (returning 3)
    let y := room n (returning 4)
    let test := fun i v => Tap150.calibrated (Timed150.j 0 i) v (a.2.1 0)
    let p := (startLeg 0 n.val).append (test 3 true)
    let q := p.append (commands (returning 3))
    let first := q.append (test 1 true)
    let last := first.append (command 0)
    let changed := last.append (test 1 false)
    let finish := changed.append (test 3 false)
    held (context89 a.2 0) ∧ ¬ held (context89 x.2 0) ∧ held (context89 y.2 0) ∧
    Complete C hr b p a ∧ Complete C hr b q x ∧ Complete C hr b first x ∧
    Complete C hr b last y ∧ Complete C hr b changed y ∧ Complete C hr b finish y ∧
    Complete C hr b (prefixAt n (returning 4)) y ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,finish.append u⟩ ↔
      InClass C gTwo (launch b) ⟨g,(prefixAt n (returning 4)).append u⟩ := by
  intro a x y test p q first last changed finish
  obtain ⟨hs,_,_,_,_,_⟩ := heldControl hc hr b h
  obtain ⟨hx,hy⟩ := moving hc hr b h
  obtain ⟨a3,y3⟩ := signThree hc hr b h
  obtain ⟨x1,y1⟩ := gateOne hc hr b h
  have sx : x.2.1 0 = a.2.1 0 := congrFun (compareCuts hc hr b h (returning 3) []).1.2.1 0
  have sy : y.2.1 0 = a.2.1 0 := congrFun (compareCuts hc hr b h (returning 4) []).1.2.1 0
  have p0 : Complete C hr b (startLeg 0 n.val) a := Time185.beforeTests C hc hr b 0 n.val
  have p1 : Complete C hr b p a :=
    (signedRead C hr b _ a p0 (Timed150.j 0 3) true _ rfl).2.1 a3
  have p2 : Complete C hr b q x :=
    (Origin188.extend C hr b p a (Interface149.eight 0) (returning 3)
      p1 (Time185.drawn 0 n.val) h).1
  have p3 : Complete C hr b first x :=
    (signedRead C hr b q x p2 (Timed150.j 0 1) true _ sx).2.1 x1
  have control := (physical hc hr b h (returning 4)).1
  have p4 : Complete C hr b last y :=
    Time185.addRun C hr b _ _ _ _ p3 (lastStep hc hr b h).2.2.1
      (perform x 0).2.1 control.2.2.1
  have p5 : Complete C hr b changed y :=
    (signedRead C hr b last y p4 (Timed150.j 0 1) false _ sy).2.1 y1
  have p6 : Complete C hr b finish y :=
    (signedRead C hr b changed y p5 (Timed150.j 0 3) false _ sy).2.1 y3
  refine ⟨hs,hx,hy,p1,p2,p3,p4,p5,p6,control,?_⟩
  intro g u
  exact (p6.2.2.2.2.2 u).trans (control.2.2.2.2.2 u).symm

end Seeker.Record300
