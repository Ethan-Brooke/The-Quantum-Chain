/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_the_actual_transient_bit_reaches_opposite_held_signs_on_the_same_three_addresses
title: A capture on the original completed service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: The internal reading present before the exchange fixes the two final signs. The source gate and input are both low again.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_updates_between_exchanges_set_a_held_sign_and_return_the_first_input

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

theorem sourceBit (v : Bool) :
    (circuit (cutAt v)).1 = false ∧ (circuit (cutAt v)).2 1 = v ∧
    ∀ i : Fin 8, i ≠ 1 → (circuit (cutAt v)).2 i = (ofCode 148).2 i := by
  rw [arrival]
  cases v <;> decide +kernel

theorem actual (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (cs : List Bool) :
    let x := room n (cutAt v)
    let z := progress x cs
    let s := reached 0 n.val home
    Complete C hr b (prefixAt n (cutAt v)) x ∧
    value (x.2.2 (Timed150.j 0 1)) = v ∧
    Complete C hr b ((prefixAt n (cutAt v)).append (sequenceWord cs)) z ∧
    (∀ i, value (z.2.1 i) = true) ∧
    context89 z.2 0 = trajectory (circuit (cutAt v)) cs ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 := by
  obtain ⟨done,lit,atCut,g,l,r⟩ := physical hc hr b h (cutAt v)
  obtain ⟨_,_,g',l',r',a⟩ := execute (room n (cutAt v)) cs
  rw [atCut] at a
  refine ⟨done,?_,appendAt hr b _ _ done lit cs,
    fun i => (congrArg value (congrFun l' i)).trans (lit i),
    a,g'.trans g,l'.trans l,r'.trans r⟩
  rw [Timed150.rawGate,atCut]
  exact (sourceBit v).2.1

theorem capture (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (k m : Nat) (hk : 2 ≤ k) :
    let x := room n (cutAt v)
    let z := stopped n v k m
    let s := reached 0 n.val home
    Complete C hr b (prefixAt n (cutAt v)) x ∧
    value (x.2.2 (Timed150.j 0 1)) = v ∧
    Complete C hr b (historyTo n v k m) z ∧
    (∀ i, value (z.2.1 i) = true) ∧ atPhase 0 z (pole v) ∧
    held (context89 z.2 0) ∧
    (context89 z.2 0).1 = false ∧ value (z.2.2 (Timed150.j 0 1)) = false ∧
    value (z.2.2 (Timed150.j 0 3)) = v ∧ value (z.2.2 (Timed150.j 0 7)) = (!v) ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 := by
  obtain ⟨a,e,d,l,t,g,o,r⟩ := actual hc hr b h v (storeBit k m)
  have p : context89 (stopped n v k m).2 0 = fieldAt (pole v) := t.trans (retained v k m hk)
  obtain ⟨f,i,j,u,w⟩ := signs v
  refine ⟨a,e,d,l,p,?_,(congrArg Prod.fst p).trans i,?_,?_,?_,g,o,r⟩
  · rw [p]
    exact congrArg Prod.snd f
  · rw [Timed150.rawGate,p]
    exact j
  · rw [Timed150.rawGate,p]
    exact u
  · rw [Timed150.rawGate,p]
    exact w

end Seeker.Latch301
