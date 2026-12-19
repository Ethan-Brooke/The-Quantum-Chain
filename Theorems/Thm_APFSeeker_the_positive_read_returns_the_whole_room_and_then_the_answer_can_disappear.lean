/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_the_positive_read_returns_the_whole_room_and_then_the_answer_can_disappear
title: The positive read returns the whole room and then the answer can disappear
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: Two successfully executed calibrated tests of gate one on one trial, with the opposite offers blocked and no lasting difference from the untested endpoint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_keys_record_exactly_the_full_original_family_on_every_completed_history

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

/-- A calibrated positive offer for each sign, with the same scratch
    form taken from the common preparation. No branch oracle. -/
theorem signedRead (C : NNReal) (hr : Respects C) (b : Bool) (p : LocalWord)
    (x : Room) (done : Complete C hr b p x)
    (j : Fin 18) (v : Bool) (scratch : Form) (hs : x.2.1 0 = scratch) :
    let w := Tap150.calibrated j v scratch
    (InClass C gTwo (launch b) ⟨gTwo,p.append w⟩ ↔ value (x.2.2 j) = v) ∧
    (value (x.2.2 j) = v → Complete C hr b (p.append w) x) ∧
    charge (p.append w) = keys := by
  intro w
  have cost : charge w ⊆ keys := Tap150.calibratedCost j v scratch
  have ok : value (x.2.2 j) = v → Complete C hr b (p.append w) x := by
    intro yes
    exact Result150.appendIdentityRead C hr b p w x done
      ((Tap150.calibratedIff j v scratch x x hs).2 ⟨yes,rfl⟩) cost
  refine ⟨⟨?_,fun yes => (ok yes).2.1⟩,ok,?_⟩
  · intro runs
    obtain ⟨⟨z,rz⟩,_⟩ := (done.2.2.2.2.2 w).1 runs
    exact ((Tap150.calibratedIff j v scratch x z hs).1 rz).1
  · rw [charge_append,done.2.2.2.1,Finset.union_eq_left.mpr cost]

theorem gateOne (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let x := room n (returning 3)
    let y := room n (returning 4)
    let j := Timed150.j 0 1
    value (x.2.2 j) = true ∧ value (y.2.2 j) = false := by
  intro x y j
  change value (x.2.2 (Timed150.j 0 1)) = true ∧ value (y.2.2 (Timed150.j 0 1)) = false
  rw [Timed150.rawGate,Timed150.rawGate]
  unfold x y
  rw [(physical hc hr b h (returning 3)).2.2.1,
    (physical hc hr b h (returning 4)).2.2.1,codes.2.1,codes.2.2.1]
  decide

/-- A single serial history. Read true, perform the actual intervening
    update, read false by the complementary positive offer. Omitting
    both offers gives exactly the same complete room and paid futures. -/
theorem twice (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let x := room n (returning 3)
    let y := room n (returning 4)
    let p := prefixAt n (returning 3)
    let s := (reached 0 n.val home).2.1 0
    let yes := Tap150.calibrated (Timed150.j 0 1) true s
    let no := Tap150.calibrated (Timed150.j 0 1) false s
    let q := p.append yes
    let r := q.append (command 0)
    Complete C hr b p x ∧
    Complete C hr b q x ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,p.append no⟩ ∧
    charge (command 0) = ∅ ∧ Executes step (command 0) x y ∧
    Complete C hr b r y ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,r.append yes⟩ ∧
    Complete C hr b (r.append no) y ∧
    Complete C hr b (p.append (command 0)) y ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(r.append no).append u⟩ ↔
      InClass C gTwo (launch b) ⟨g,(p.append (command 0)).append u⟩ := by
  intro x y p s yes no q r
  let j := Timed150.j 0 1
  obtain ⟨a,z,go,_,d,_⟩ := lastStep hc hr b h
  have sx : x.2.1 0 = s := congrFun (physical hc hr b h (returning 3)).2.2.2.2.1 0
  have sy : y.2.1 0 = s := congrFun (physical hc hr b h (returning 4)).2.2.2.2.1 0
  obtain ⟨hi,lo⟩ := gateOne hc hr b h
  have t : Complete C hr b q x := (signedRead C hr b p x a j true s sx).2.1 hi
  have m : Complete C hr b r y :=
    Time185.addRun C hr b _ _ _ _ t go (perform x 0).2.1 d.2.2.1
  have f : Complete C hr b (r.append no) y := (signedRead C hr b r y m j false s sy).2.1 lo
  refine ⟨a,t,?_,z,go,m,?_,f,d,?_⟩
  · intro runs
    exact (by decide : true ≠ false) (hi.symm.trans ((signedRead C hr b p x a j false s sx).1.mp runs))
  · intro runs
    exact Bool.false_ne_true (lo.symm.trans ((signedRead C hr b r y m j true s sy).1.mp runs))
  · intro g u
    exact (f.2.2.2.2.2 u).trans (d.2.2.2.2.2 u).symm

end Seeker.Record300
