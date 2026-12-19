/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_the_two_signs_survive_every_finite_number_of_further_knocks_and_rereads
title: Repeated paid access and complete re-entry by knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: A matching signed probe returns the entire room on every repetition. Equal knock counts leave opposite gate 3 answers. The tested value can rotate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_transient_bit_reaches_opposite_held_signs_on_the_same_three_addresses

set_option autoImplicit false

namespace Seeker.Latch301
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

variable {C : NNReal} {n : Fin 4}

theorem turns (r : Nat) :
    nextPhase (pole false) r = nextPhase (pole true) r + 2 ∧
    eight (nextPhase (pole false) r) 3 = (!eight (nextPhase (pole true) r) 3) := by
  have pair : nextPhase (pole false) r = nextPhase (pole true) r + 2 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [nextPhase,ih,nextPhase]
      exact add_right_comm _ _ _
  refine ⟨pair,?_⟩
  rw [pair]
  exact (show ∀ p : Fin 4, eight (p+2) 3 = (!eight p 3) by decide +kernel) _

theorem repeatPaid (hr : Respects C) (b : Bool) (p : LocalWord) (x : Room)
    (done : Complete C hr b p x) (hs : x.2.1 0 = (reached 0 n.val home).2.1 0)
    (j : Fin 8) (v : Bool) (e : value (x.2.2 (Timed150.j 0 j)) = v) (a : Nat) :
    Complete C hr b (p.append (repetitions (readingWord n j v) a)) x := by
  induction a with
  | zero =>
    exact Time185.addRun C hr b p (.nil _) x x done rfl (Finset.empty_subset _) done.2.2.1
  | succ a ih =>
    rw [repetitions,← Word.append_assoc]
    exact (signedRead C hr b _ x ih _ v _ hs).2.1 e

theorem afterKnocks (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (k m : Nat) (hk : 2 ≤ k) (r : Nat) :
    let x := stopped n v k m
    let y := reached 0 r x
    let q := (historyTo n v k m).append (knocks 0 r)
    let a := eight (nextPhase (pole v) r) 3
    Complete C hr b q y ∧ held (context89 y.2 0) ∧
    (∀ e, InClass C gTwo (launch b) ⟨gTwo,q.append (readingWord n 3 e)⟩ ↔ a = e) ∧
    ∀ j, Complete C hr b (q.append (repetitions (readingWord n 3 a) j)) y := by
  intro x y q a
  obtain ⟨_,_,done,lit,phase,_,_,_,_,_,_,listed,_⟩ := capture hc hr b h v k m hk
  have run : Complete C hr b q y :=
    Time185.addRun C hr b _ _ _ _ done (Prepare150.runs 0 x r) (Prepare150.cost 0 r)
      (Prepare150.task C hr 0 r x lit done.2.2.1)
  have right : context89 y.2 0 = fieldAt (nextPhase (pole v) r) :=
    Prepare150.go 0 x _ phase r
  have sign : value (y.2.2 (Timed150.j 0 3)) = a := by
    rw [Timed150.rawGate,right]
    rfl
  have hs : y.2.1 0 = (reached 0 n.val home).2.1 0 :=
    congrFun ((Prepare150.own 0 r x).trans listed) 0
  refine ⟨run,?_,?_,repeatPaid hr b q y run hs 3 a sign⟩
  · rw [right]
    exact (Interface149.eightAll _ _).mpr ⟨_,rfl,rfl⟩
  · intro e
    exact (signedRead C hr b q y run _ e _ hs).1.trans (by rw [sign])

/-- Optional diagnostic before capture, the same transfer, then a test of the
cleared gate, any number of matching sign probes and a check of the other sign. -/
theorem onOneHistory (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (k m : Nat) (hk : 2 ≤ k) (a : Nat) :
    let x := room n (cutAt v)
    let z := stopped n v k m
    let first := (prefixAt n (cutAt v)).append (readingWord n 1 v)
    let saved := first.append (sequenceWord (storeBit k m))
    let cleared := saved.append (readingWord n 1 false)
    let seen := cleared.append (repetitions (readingWord n 3 v) a)
    Complete C hr b first x ∧ Complete C hr b saved z ∧ Complete C hr b cleared z ∧
    Complete C hr b seen z ∧ Complete C hr b (seen.append (readingWord n 7 (!v))) z := by
  intro x z first saved cleared seen
  obtain ⟨d,src,_,_,_,_,_,j,t,u,_,l,_⟩ := capture hc hr b h v k m hk
  obtain ⟨_,lit,_,_,own,_⟩ := physical hc hr b h (cutAt v)
  have sx := congrFun own 0
  have sz := congrFun l 0
  have f : Complete C hr b first x := (signedRead C hr b _ x d _ v _ sx).2.1 src
  have g : Complete C hr b saved z := appendAt hr b first x f lit _
  have o : Complete C hr b cleared z := (signedRead C hr b saved z g _ false _ sz).2.1 j
  have r : Complete C hr b seen z := repeatPaid hr b _ _ o sz 3 v t a
  exact ⟨f,g,o,r,(signedRead C hr b seen z r _ (!v) _ sz).2.1 u⟩

end Seeker.Latch301
