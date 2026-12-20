/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_sign_offer_serves_the_original_full_task_and_gives_the_exact_paid_domain
title: The sign offer serves the full original family and its exact paid domain costs three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The sign offer serves the full original family and its exact paid domain costs three keys. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_cancelled_sector_has_one_successful_sign_offer_and_it_costs_no_new_key
import Theorems.Thm_APFSeeker_the_extra_sign_is_symmetric_in_the_members_and_each_code_has_disjoint_presentations
import Theorems.Thm_APFSeeker_paid_futures_after_the_original_service_agree_exactly_on_the_eighteen_mark_values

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

theorem signStep (G : APFPaper6.TiedGrid.St) (x y : D) :
    Executes step (relationStep x y) (G,canonical97 x y) (G,relationMemory x y) ∧
      charge (relationStep x y) ⊆ keys := by
  unfold relationStep
  cases h : group97 x
  · exact ⟨(offerRuns _ _ _ _ _).mpr ⟨h,rfl,rfl⟩,offerCost _⟩
  · refine ⟨(branchRuns97 _ _ _ _ _).mpr ⟨h.symm,?_⟩,branchCost97 true⟩
    simp [relationMemory,relationCode,h,packed97]

theorem signRun (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    let cut := start site e (canonical97 x y)
    Executes step (setWord94 (state x) (state y)) s cut ∧
    Executes step (relationStep x y) cut (start site e (relationMemory x y)) ∧
    Executes step (relationPrep x y) s (start site e (relationMemory x y)) ∧ charge (relationPrep x y) ⊆ keys := by
  intro s cut
  obtain ⟨pre,cost⟩ := setMemory94 (state x) (state y) s
  have go : Executes step (relationStep x y) cut (start site e (relationMemory x y)) :=
    (signStep _ x y).1
  refine ⟨pre,go,(executes_append step _ _ _ _).2 ⟨cut,pre,go⟩,?_⟩
  rw [relationPrep,charge_append]
  exact Finset.union_subset cost (signStep s.1 x y).2

theorem signWhole (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) :
    let s := start site e m
    let n := relationMemory x y
    let z := flatFinish n
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e n) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut e n) (flatWrite n) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite n) z ∧
    Executes step (relationHistory x y) s z ∧ InClass C gTwo s ⟨gTwo,relationHistory x y⟩ ∧
    satisfies C hr z ∧ charge (relationHistory x y) = keys ∧ ∀ ε, bill86 ε (relationHistory x y) = 3*ε := by
  obtain ⟨_,_,go,cost⟩ := signRun e m x y
  exact Service097.serves97 C hc hr e m _ _ go cost

theorem afterSign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (k : Ctx) (q : Word Fr gTwo k) :
    paidFuture C (start site e m) (relationHistory x y) k q ↔
    (∃ r, Executes step q (flatFinish (relationMemory x y)) r) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,run,_,_,cost,_⟩ := signWhole C hc hr e m x y
  exact spent run cost k q

theorem signTest (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (x y : D) (j : Fin 18) :
    let w := (relationHistory x y).append (cellTest90 j)
    let s := start site e m
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo s ⟨gTwo,w⟩ ↔ value ((relationMemory x y).2 j) = true) ∧
    (value ((relationMemory x y).2 j) = true → ∃ z, Executes step w s z ∧ satisfies C hr z ∧
      ∀ (k : Ctx) (q : Word Fr gTwo k), paidFuture C s w k q ↔
        (∃ r, Executes step q z r) ∧
          calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo) := by
  obtain ⟨_,_,_,_,_,run,_,task,cost,_⟩ := signWhole C hc hr e m x y
  obtain ⟨price,amount,iff,ok⟩ := Service097.checked97 C hc hr _ _ _ j run cost task
  refine ⟨price,amount,iff,?_⟩
  intro pos
  obtain ⟨z,exec,met⟩ := ok pos
  exact ⟨z,exec,met,spent exec price⟩

theorem signRead (x y : D) : read97 (relationMemory x y) = relationCode x y := by
  unfold relationMemory
  generalize relationCode x y = t
  obtain ⟨i,j,k⟩ := t
  cases i <;> cases j <;> cases k <;> rfl

theorem signProfile (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y u v : D) :
    let s := start site e m
    paidFuture C s (relationHistory x y) = paidFuture C s (relationHistory u v) ↔ relationCode x y = relationCode u v := by
  intro s
  obtain ⟨_,_,_,_,_,left,_,task,cost,_⟩ := signWhole C hc hr e m x y
  obtain ⟨_,_,_,_,_,right,_,met,price,_⟩ := signWhole C hc hr e m u v
  constructor
  · intro same
    have cell := (allFutures C hc hr left right cost price task met).mp same
    exact (signRead x y).symm.trans
      ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans (signRead u v))
  · intro same
    have eq : relationMemory x y = relationMemory u v := congrArg raw97 same
    rw [eq] at left
    exact sameEnd left right cost price

end Seeker.Persistence308
