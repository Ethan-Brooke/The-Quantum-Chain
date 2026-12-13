/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_pos_flag_statements_for_signed_circuit_records
title: Pos flag in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, PosFlag140.lean and its original source and build records.
statement: Both trials actually post their Boolean. The extra positive test can run only on the crossed trial. Every successful tested continuation retains the full task.
-/
import Definitions.Def_APFSeeker_ThePosFlagForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.PosFlag140

open APFPaper1.Continuation APFOne APFOne.TurnWriter APFMark.Inside LawsOfForm

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Return (satisfies)

open Seeker.Price086 (bill86)

open Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

open Seeker.Families090 (cellTest90 cellTestRuns90)

theorem execute (k : Fin 2) (s : Room) : Executes step (write k) s (out k s) := by
  refine ⟨out k s,⟨trivial,Prod.ext rfl (Prod.ext ?_ ?_).symm⟩,rfl⟩
  · exact funext (a_listed_cell_drawn_is_that_cell _ s.2)
  · funext j
    change drawCell _ _ (if j.val = (destination k).val then _ else _) =
      (if j.val = (destination k).val then _ else _)
    split
    · rfl
    · exact a_cell_off_the_list_drawn_is_that_cell _ s.2 j

theorem comparison (k : Fin 2) (s : Room) :
    value ((out k s).2.2 (destination k)) =
    ((now (context89 s.2 k)).1 == (other (context89 s.2 k)).1) := by
  have v : value ((out k s).2.2 (destination k)) =
      (value (s.2.2 (firstNow k)) == value (s.2.2 (firstOther k))) := by
    simp only [out,compareExpr,drawCell]
    change (!(value (drawCell _ s.2 (off (firstNow k))) || value (drawCell _ s.2 (off (firstOther k)))) ||
      !(!value (drawCell _ s.2 (off (firstNow k))) || !value (drawCell _ s.2 (off (firstOther k))))) = _
    rw [show drawCell _ s.2 (off (firstNow k)) = s.2.2 (firstNow k) from
        a_cell_off_the_list_drawn_is_that_cell _ s.2 _,
        show drawCell _ s.2 (off (firstOther k)) = s.2.2 (firstOther k) from
        a_cell_off_the_list_drawn_is_that_cell _ s.2 _]
    cases value (s.2.2 (firstNow k)) <;> cases value (s.2.2 (firstOther k)) <;> rfl
  rw [v]
  fin_cases k <;> rfl

theorem preserves (k : Fin 2) (s : Room) :
    (out k s).1 = s.1 ∧ (out k s).2.1 = s.2.1 ∧
      now (context89 (out k s).2 k) = now (context89 s.2 k) ∧
      other (context89 (out k s).2 k) = other (context89 s.2 k) ∧
      ∀ j, j ≠ destination k → (out k s).2.2 j = s.2.2 j := by
  refine ⟨rfl,rfl,?_,?_,fun j h => by
    have hj : j.val ≠ (destination k).val := fun eq => h (Fin.ext eq)
    simp [out,hj]⟩ <;> fin_cases k <;> rfl

theorem keepTask (C : NNReal) (hr : Respects C) (k : Fin 2) (s : Room) (h : satisfies C hr s) :
    satisfies C hr (out k s) := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (out k s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d; exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases k <;> fin_cases i <;> exact ok

theorem writeCost (k : Fin 2) : charge (write k) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire k))) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (wire k)

theorem branchRuns (crossed : Bool) (k : Fin 2) (s : Room) :
    Executes step (branch crossed k) s (out k (before crossed k s)) := by
  cases crossed
  · exact execute k s
  · exact (executes_append step _ _ _ _).mpr ⟨_,ClockWire140.runs k s,execute k _⟩

private theorem heldBits : ∀ r : Ring, held r → (now r).1 = !(other r).1 := by
  rw [APFOccupant.HeldRing.forall_held]; decide

theorem branchBit (crossed : Bool) (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    value ((out k (before crossed k s)).2.2 (destination k)) = crossed := by
  rw [comparison]
  have rel := heldBits _ h
  cases crossed
  · change ((now (context89 s.2 k)).1 == (other (context89 s.2 k)).1) = false
    rw [rel]
    cases (other (context89 s.2 k)).1 <;> rfl
  · change ((now (context89 (ClockWire140.finish k s).2 k)).1 ==
       (other (context89 (ClockWire140.finish k s).2 k)).1) = true
    obtain ⟨h1,h2⟩ := ClockWire140.rawSlots k s
    rw [h1,h2,rel]
    generalize other (context89 s.2 k) = x
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> rfl

/-- Starting with an actually executed, fully paid pre, append either the fixed
write alone or the selective move followed by that same write. -/
theorem extend {x s : Room} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (k : Fin 2) (crossed : Bool) (pre : Word Fr gTwo gTwo)
    (served : Executes step pre x s) (paid : charge pre = keys)
    (met : satisfies C hr s) (h : held (context89 s.2 k)) :
    let w := pre.append (branch crossed k)
    let z := out k (before crossed k s)
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    value (z.2.2 (destination k)) = crossed ∧
    (InClass C gTwo x ⟨gTwo,w.append (cellTest90 (destination k))⟩ ↔ crossed = true) ∧
    charge (w.append (cellTest90 (destination k))) = keys ∧
    (∀ {t : APFOne.Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro w z
  have go : Executes step w x z := (executes_append step _ _ _ _).mpr ⟨s,served,branchRuns crossed k s⟩
  have cost : charge (branch crossed k) ⊆ keys := by
    cases crossed
    · exact writeCost k
    · unfold branch; simp only [if_true,charge_append]
      exact Finset.union_subset (ClockWire140.coveredKeys k) (writeCost k)
  have full : charge w = keys := by
    rw [show w = pre.append (branch crossed k) from rfl,charge_append,paid,Finset.union_eq_left.mpr cost]
  have ok := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have flag := branchBit crossed k s h
  obtain ⟨test,testCost,_⟩ := Guard138.appendTest C hc (destination k) w go full
  refine ⟨go,⟨⟨z,go⟩,?_⟩,keepTask C hr k _ ?_,full,Service097.priced97 _ full,flag,
    test.trans ((cellTestRuns90 C z _).trans ?_),testCost,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rwa [full]
  · cases crossed
    · exact met
    · exact ClockWire140.task C hr k s met
  · rw [show value (z.2.2 (destination k)) = crossed from flag]
  · intro t u; rw [Close124.fitsAfter C _ go,full]

/-- Both trials actually post their Boolean. The extra positive test can run only
on the crossed trial. Every successful tested continuation retains the full task. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (crossed : Bool) :
    let x := APFOne.FirstPairRecord.start site b named83
    let s := afterService89 named83
    let z := out k (before crossed k s)
    let w := serveThenSettle89.append (branch crossed k)
    let test : Word Fr gTwo gTwo := cellTest90 (destination k)
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ satisfies C hr z ∧
    value (z.2.2 (destination k)) = crossed ∧ charge w = keys ∧
    (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo x ⟨gTwo,w.append test⟩ ↔ crossed = true) ∧
    charge (w.append test) = keys ∧ (∀ ε, bill86 ε (w.append test) = 3*ε) ∧
    (∀ r : Room, Executes step test z r → satisfies C hr r ∧
      ∀ {t : APFOne.Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(w.append test).append u⟩ ↔
          (∃ v, Executes step u r v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro x s z w test
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,_,paid,_,met,_,both⟩ := Domain089.namedFirst89 C hc hr b
  obtain ⟨go,ad,good,total,price,bit,use,testCost,_⟩ :=
    extend C hc hr k crossed serveThenSettle89 served paid met (both k)
  refine ⟨go,ad,good,bit,total,price,use,testCost,Service097.priced97 _ testCost,?_⟩
  intro r run
  have own (i : Fin 2) : value (z.2.1 i) = true := by
    cases crossed <;> exact Knock132.ownAtSettlement named83 i
  refine ⟨Guard138.taskAfterTest C hr _ own good run,?_⟩
  have trial : Executes step (w.append test) x r := (executes_append step _ _ _ _).mpr ⟨z,go,run⟩
  intro t u
  have criterion := Close124.fitsAfter C (w.append test) trial u
  have paidTest : charge (w.append test) = keys := testCost
  rw [paidTest] at criterion
  exact criterion

end Seeker.PosFlag140
