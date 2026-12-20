/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_whole_paid_profile_and_the_two_held_states_at_the_finish_are_both_reached
title: Both outputs stay held at the finish with the full spent-prefix future and test bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: Both outputs stay held at the finish with the full spent-prefix future and test bills. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_common_exchange_commutes_with_the_raw_packing_and_the_source_can_be_held_before_it_moves
import Theorems.Thm_APFSeeker_a_held_output_transported_by_the_common_half_turn_forces_a_paid_difference

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFMark.Inside (readsCell firstOf secondOf)
open APFPaper5.K1.SideAndRing

theorem stillHeld (x y : D) :
    let m := (flatFinish (output x y)).2
    held (readsCell (firstOf m)) ∧ held (readsCell (secondOf m)) := by
  intro m
  have h : m.2 = (output x y).2 := funext (Service097.off97 _)
  have eq (a b : Memory) (k : a.2 = b.2) :
      readsCell (firstOf a) = readsCell (firstOf b) ∧ readsCell (secondOf a) = readsCell (secondOf b) := by
    obtain ⟨a₀,a₁⟩ := a
    obtain ⟨b₀,b₁⟩ := b
    change a₁ = b₁ at k
    subst b₁
    exact ⟨rfl,rfl⟩
  rw [(eq _ _ h).1,(eq _ _ h).2]
  exact (heldOutputs x y).2.2

theorem onward (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (l r : Bool) (k : Ctx) (q : Word Fr gTwo k) :
    paidFuture C (start site e m) (trial x y l r) k q ↔
    (∃ t, Executes step q (flatFinish (result x y l r)) t) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,go,_,_,cost,_⟩ := exactService C hc hr e m x y l r
  exact spent go cost k q

theorem probe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (x y : D) (l r : Bool) (j : Fin 18) :
    let w := (trial x y l r).append (cellTest90 j)
    let s := start site e m
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo s ⟨gTwo,w⟩ ↔ value ((result x y l r).2 j) = true) ∧
    (value ((result x y l r).2 j) = true → ∃ z, Executes step w s z ∧ satisfies C hr z ∧
      ∀ (k : Ctx) (q : Word Fr gTwo k), paidFuture C s w k q ↔
        (∃ t, Executes step q z t) ∧
          calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo) := by
  obtain ⟨_,_,_,_,_,run,_,task,cost,_⟩ := exactService C hc hr e m x y l r
  obtain ⟨price,amount,iff,ok⟩ := Service097.checked97 C hc hr _ _ _ j run cost task
  refine ⟨price,amount,iff,?_⟩
  intro pos
  obtain ⟨z,exec,met⟩ := ok pos
  exact ⟨z,exec,met,spent exec price⟩

theorem exactProfile (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y u v : D) (l r i j : Bool) :
    let s := start site e m
    paidFuture C s (trial x y l r) = paidFuture C s (trial u v i j) ↔
    relationCode (turn l x) (turn r y) = relationCode (turn i u) (turn j v) := by
  intro s
  obtain ⟨_,_,_,_,_,left,_,task,cost,_⟩ := exactService C hc hr e m x y l r
  obtain ⟨_,_,_,_,_,right,_,met,price,_⟩ := exactService C hc hr e m u v i j
  rw [← pairCode]
  constructor
  · intro same
    have cells := (allFutures C hc hr left right cost price task met).mp same
    obtain ⟨a,b⟩ := outputReads (turn l x) (turn r y)
    obtain ⟨c,d⟩ := outputReads (turn i u) (turn j v)
    exact Prod.ext (a.symm.trans ((congrArg₂ Prod.mk (cells 4) (cells 8)).trans c))
      (b.symm.trans ((congrArg₂ Prod.mk (cells 13) (cells 17)).trans d))
  · intro h
    have eq : result x y l r = result u v i j := by unfold result output; rw [h]
    rw [eq] at left
    exact sameEnd left right cost price

end Seeker.Persistence309
