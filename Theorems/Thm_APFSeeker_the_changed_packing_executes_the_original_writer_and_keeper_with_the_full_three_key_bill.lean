/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_changed_packing_executes_the_original_writer_and_keeper_with_the_full_three_key_bill
title: Both original starts execute the changed packing and the entire original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: Both original starts execute the changed packing and the entire original service. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_guard_can_keep_the_axis_of_the_second_sum_with_the_original_two_mark_keys

set_option autoImplicit false

namespace Seeker.Persistence308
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

theorem prepareRun (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    let cut := start site e (canonical97 x y)
    Executes step (setWord94 (state x) (state y)) s cut ∧
    Executes step (branch (group97 x)) cut (start site e (memory x y)) ∧
    Executes step (prepare x y) s (start site e (memory x y)) ∧ charge (prepare x y) ⊆ keys := by
  intro s cut
  obtain ⟨pre,cost⟩ := setMemory94 (state x) (state y) s
  have go : Executes step (branch (group97 x)) cut (start site e (memory x y)) :=
    (branchRun _ x y _ _).2 ⟨rfl,rfl⟩
  refine ⟨pre,go,(executes_append step _ _ _ _).2 ⟨cut,pre,go⟩,?_⟩
  rw [prepare,charge_append]
  exact Finset.union_subset cost (branchCost _)

theorem whole (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    let n := memory x y
    let z := flatFinish n
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e n) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut e n) (flatWrite n) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite n) z ∧
    Executes step (history x y) s z ∧ InClass C gTwo s ⟨gTwo,history x y⟩ ∧
    satisfies C hr z ∧ charge (history x y) = keys ∧ ∀ ε, bill86 ε (history x y) = 3*ε := by
  obtain ⟨_,_,go,cost⟩ := prepareRun e m x y
  exact Service097.serves97 C hc hr e m _ _ go cost

theorem spent {C : NNReal} {s z : Room} {w : LocalWord}
    (run : Executes step w s z) (cost : charge w = keys)
    (h : Ctx) (q : Word Fr gTwo h) :
    paidFuture C s w h q ↔ (∃ r, Executes step q z r) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨h,q⟩) ≤ cap C gTwo := by
  have price : charge (w.append q) = keys ∪ resource gTwo ⟨h,q⟩ :=
    (charge_append w q).trans (congrArg (fun k => k ∪ charge q) cost)
  constructor
  · rintro ⟨⟨y,hist⟩,bound⟩
    obtain ⟨p,pre,post⟩ := (executes_append step _ _ _ _).1 hist
    have eq := (Pair083.reached83 _ pre).symm.trans (Pair083.reached83 _ run)
    subst p
    exact ⟨⟨y,post⟩,by change calibration gTwo (charge _) ≤ cap C gTwo at bound; rwa [price] at bound⟩
  · rintro ⟨⟨y,post⟩,bound⟩
    exact ⟨⟨y,(executes_append step _ _ _ _).2 ⟨_,run,post⟩⟩,
      by change calibration gTwo (charge _) ≤ cap C gTwo; rwa [price]⟩

theorem afterHistory (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (k : Ctx) (q : Word Fr gTwo k) :
    paidFuture C (start site e m) (history x y) k q ↔
    (∃ r, Executes step q (flatFinish (memory x y)) r) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,run,_,_,cost,_⟩ := whole C hc hr e m x y
  exact spent run cost k q

end Seeker.Persistence308
