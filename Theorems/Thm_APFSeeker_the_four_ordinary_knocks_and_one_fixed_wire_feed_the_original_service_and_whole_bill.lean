/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_four_ordinary_knocks_and_one_fixed_wire_feed_the_original_service_and_whole_bill
title: The rest and actual knock histories share a fixed wire and run the complete original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The rest and actual knock histories share a fixed wire and run the complete original task. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_mark_knocks_on_each_held_ring_reach_the_actual_half_turned_source
import Theorems.Thm_APFSeeker_the_whole_paid_profile_and_the_two_held_states_at_the_finish_are_both_reached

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

theorem sameRoute (e : Bool) (m : Memory) (x y : D) (t : Bool) :
    let s := start site e m
    let c₀ := start site e (canonical97 x y)
    let c₁ := start site e (feed x y t)
    let z := start site e (destination x y t)
    Executes step (setWord94 (state x) (state y)) s c₀ ∧
    Executes step (shift t) c₀ c₁ ∧
    Executes step fixedOut c₁ z ∧
    Executes step (leg x y t) s z ∧ charge (leg x y t) ⊆ keys := by
  intro s c₀ c₁ z
  obtain ⟨pre,cost⟩ := setMemory94 (state x) (state y) s
  have sh := actualRun s.1 (canonical97 x y) t
  have go : Executes step fixedOut c₁ z := ⟨_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨pre,sh.1,go,?_,?_⟩
  · exact (executes_append step _ _ _ _).mpr
      ⟨c₁,(executes_append step _ _ _ _).mpr ⟨c₀,pre,sh.1⟩,go⟩
  · rw [leg,charge_append,charge_append]
    refine Finset.union_subset (Finset.union_subset cost sh.2) ?_
    change keptFrag gTwo gTwo gTwo (wire97 _) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Seeker.Dispatch.wireCost _

theorem ordinaryService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (t : Bool) :
    let s := start site e m
    let n := destination x y t
    let z := flatFinish n
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e n) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut e n) (flatWrite n) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite n) z ∧
    Executes step (ordinary x y t) s z ∧ InClass C gTwo s ⟨gTwo,ordinary x y t⟩ ∧
    satisfies C hr z ∧ charge (ordinary x y t) = keys ∧ ∀ ε, bill86 ε (ordinary x y t) = 3*ε := by
  obtain ⟨_,_,_,go,cost⟩ := sameRoute e m x y t
  exact Service097.serves97 C hc hr e m _ _ go cost

theorem afterOrdinary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (t : Bool) (k : Ctx) (q : Word Fr gTwo k) :
    paidFuture C (start site e m) (ordinary x y t) k q ↔
    (∃ v, Executes step q (flatFinish (destination x y t)) v) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,go,_,_,cost,_⟩ := ordinaryService C hc hr e m x y t
  exact spent go cost k q

theorem ordinaryProbe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (x y : D) (t : Bool) (j : Fin 18) :
    let w := (ordinary x y t).append (cellTest90 j)
    let s := start site e m
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo s ⟨gTwo,w⟩ ↔ value ((destination x y t).2 j) = true) ∧
    (value ((destination x y t).2 j) = true → ∃ z, Executes step w s z ∧ satisfies C hr z ∧
      ∀ (k : Ctx) (q : Word Fr gTwo k), paidFuture C s w k q ↔
        (∃ t, Executes step q z t) ∧
          calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo) := by
  obtain ⟨_,_,_,_,_,run,_,task,cost,_⟩ := ordinaryService C hc hr e m x y t
  obtain ⟨price,amount,iff,ok⟩ := Service097.checked97 C hc hr _ _ _ j run cost task
  refine ⟨price,amount,iff,?_⟩
  intro pos
  obtain ⟨z,exec,met⟩ := ok pos
  exact ⟨z,exec,met,spent exec price⟩

end Seeker.Persistence309
