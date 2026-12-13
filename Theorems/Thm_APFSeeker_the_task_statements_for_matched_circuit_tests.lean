/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_task_statements_for_matched_circuit_tests
title: Task in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Task151.lean and its original source and build records.
statement: A whole admissible original prefix transfers its task and its paid suffix language to the actual reached state of an equivalent representative.
-/
import Definitions.Def_APFSeeker_TheTaskForMatchedCircuitTests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper6.TiedGrid (pairRec)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch)

open Seeker.Cells151 (residual)

open Seeker.Return (satisfies)

namespace Seeker.Task151

theorem pairCheap : charge pairRead ⊆ keys := by
  change (({pairRec (0,0) site false} : Finset APFPaper6.TiedGrid.Rc).map (inlE gTwo) ∪ ∅) ⊆ resource gTwo (pKeepTwo site).val
  rw [Finset.union_empty,ServingMotion.original_records]
  exact Finset.subset_union_left

theorem pairIff (C : NNReal) (s : Room) (fit : calibration gTwo keys ≤ cap C gTwo) :
    residual C s ⟨gTwo,pairRead⟩ ↔ pairBit s = true := by
  constructor
  · rintro ⟨⟨t,_,⟨guard,_⟩,_⟩,_⟩
    exact guard
  · intro h
    refine ⟨⟨s,s,⟨h,rfl⟩,rfl⟩,?_⟩
    change calibration gTwo (keys ∪ charge pairRead) ≤ cap C gTwo
    rwa [Finset.union_eq_left.mpr pairCheap]

/-- The original whole carried task can be recovered from the suffix language
on the paid cut, even if the two raw grids differ. -/
theorem recover (C : NNReal) (hr : Respects C) (s t : Room)
    (fit : calibration gTwo keys ≤ cap C gTwo)
    (same : residual C s = residual C t) (met : satisfies C hr s) : satisfies C hr t := by
  have mp := Cells151.allValues C s t fit same
  let other : Room := (s.1,t.2)
  have agree : InClass C gTwo s = InClass C gTwo other :=
    ReturnTest.agree_gives_same_profile C s other ⟨rfl,mp⟩
  have eqClass : Return.cls C s = Return.cls C other := Quot.sound agree
  have clone : satisfies C hr other := fun d hd => by rw [← eqClass]; exact met d hd
  have eqBit : pairBit s = pairBit t := Bool.eq_iff_iff.mpr <|
    (pairIff C s fit).symm.trans <| (Iff.of_eq (congrFun same ⟨gTwo,pairRead⟩)).trans (pairIff C t fit)
  intro d hd
  have good := clone d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
  change a.val other = true at good
  change a.val t = true
  rcases Finset.mem_insert.mp ha with eq | rest
  · subst a
    change pairBit t = true
    exact eqBit.symm.trans (show pairBit s = true from good)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rest
    exact good

/-- A whole admissible original prefix transfers its task and its paid suffix
language to the actual reached state of an equivalent representative. -/
theorem carry (C : NNReal) (hr : Respects C) (x y s : Room) (w : LocalWord)
    (same : Return.cls C x = Return.cls C y) (run : Executes step w x s)
    (ad : InClass C gTwo x ⟨gTwo,w⟩) (paid : charge w = keys) (met : satisfies C hr s) :
    ∃ t, Executes step w y t ∧ satisfies C hr t ∧ residual C s = residual C t ∧
      ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo y ⟨g,w.append u⟩ ↔
       (∃ v, Executes step u t v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨t,rt⟩ := ((Profile151.admissible same _).mp ad).1
  have fit := ad.2
  change calibration gTwo (charge w) ≤ cap C gTwo at fit
  rw [paid] at fit
  have eq : residual C s = residual C t := by
    funext u
    apply propext
    simpa only [Cells151.residual,paid] using Profile151.spent same w run rt u.2
  exact ⟨t,rt,recover C hr s t fit eq met,eq,fun u => by rw [Close124.fitsAfter C _ rt,paid]⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let wTest := fun w => Recognition150.test w k n
      let z := Series150.stage k (Prepare150.reached k n.val Trial150.home) 4
      ∀ (y : Room), Return.cls C (launch b) = Return.cls C y → ∀ w : Identify150.Wiring,
        (InClass C gTwo y ⟨gTwo,wTest w⟩ ↔ Recognition150.SameWires w) ∧
        (Recognition150.SameWires w → ∃ t, Executes step (wTest w) y t ∧ satisfies C hr t ∧
          residual C z = residual C t ∧ charge (wTest w) = keys ∧
          (∀ ε : NNReal, Price086.bill86 ε (wTest w) = 3 * ε) ∧
          ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo y ⟨g,(wTest w).append u⟩ ↔
            (∃ v, Executes step u t v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  obtain ⟨orig,n,hp,all⟩ := Recognition150.named C hc hr b k
  refine ⟨orig,n,?_⟩
  dsimp only
  intro y same w
  refine ⟨(Profile151.admissible same _).symm.trans (all w).1,?_⟩
  intro fit
  obtain ⟨run,ad,met,paid,bill,_⟩ := ((all w).2 fit).1
  obtain ⟨t,rt,task,eq,future⟩ := carry C hr _ _ _ _ same run ad paid met
  exact ⟨t,rt,task,eq,paid,bill,@future⟩

end Seeker.Task151
