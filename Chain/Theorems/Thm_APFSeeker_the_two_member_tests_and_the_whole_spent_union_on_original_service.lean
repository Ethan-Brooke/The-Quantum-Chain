/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_the_two_member_tests_and_the_whole_spent_union_on_original_service
title: The serial pair, the actual positive read and the original whole three-address bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: The serial pair, the actual positive read and the original whole three-address bill. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_native_wire_realizes_the_permutation_and_the_second_output_is_testable

set_option autoImplicit false

namespace Seeker.Fiber220

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings Seeker.Held094
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

theorem sampleRun (a x : Bool) (s : Room) :
    Executes step (segment a x) s (cut a x s) ∧ charge (segment a x) ⊆ keys := by
  have e := setMemory94 (member a x) (cell false false) s
  constructor
  · apply (executes_append step (sample a x) pulse s (cut a x s)).mpr
    exact ⟨_, e.1, executes _⟩
  · rw [segment, charge_append, free, Finset.union_empty]
    exact e.2

theorem taskWith (C : NNReal) (hr : Respects C) (s : Room) (m : Memory)
    (met : satisfies C hr s) (own : ∀ i : Fin 2, value (m.1 i) = true) :
    satisfies C hr (s.1,m) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (s.1,m) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    change sideAt twoModulators.dims twoModulators.content i m = true
    simp only [sideAt, own i, Bool.true_or]

theorem taskBoth (C : NNReal) (hr : Respects C) (s : Room) (met : satisfies C hr s)
    (a x : Bool) : satisfies C hr (s.1, mem a x) ∧ satisfies C hr (cut a x s) := by
  exact ⟨taskWith C hr s _ met (fun _ => rfl), taskWith C hr s _ met (fun i => by
    rw [listed]
    rfl)⟩

theorem fullCost (a : Bool) : charge (path a) = keys := by
  rw [path, charge_append, Coupling.cost.2.1, twice, charge_append]
  exact Finset.union_eq_left.mpr (Finset.union_subset
    (sampleRun a false (flatFinish named83)).2 (sampleRun a true (flatFinish named83)).2)

theorem checkedCost (a : Bool) : charge ((path a).append test) = keys := by
  rw [charge_append, fullCost, Finset.union_eq_left.mpr testCost]

/-- A successful probe brings the selected marked cell into both listed
positions. No claim about a negative record on the other offer. -/
theorem checked (C : NNReal) (hr : Respects C) (s : Room) (met : satisfies C hr s) :
    ∃ z, Executes step test (cut true true s) z ∧ satisfies C hr z := by
  let m := runWire twoModulators.dims (APFMark.Words.bringIn twoModulators 8)
    (change (mem true true))
  have draw (i : Fin 2) : value (m.1 i) = true := atEight true true
  refine ⟨(s.1,m), ?_, taskWith C hr s m met draw⟩
  exact ⟨(s.1,m), ⟨trivial,rfl⟩, (s.1,m), ⟨draw 0,rfl⟩, rfl⟩

/-- One common original prefix. Each of the two chosen histories presents
both members in order on one receiver and probes the second result. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := flatFinish named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x s ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) s ∧
    satisfies C hr s ∧ charge Coupling.trial = keys ∧ charge pulse = ∅ ∧
    (∀ a, Executes step (segment a false) s (cut a false s) ∧
      Executes step (segment a true) (cut a false s) (cut a true s) ∧
      (∀ j, satisfies C hr (s.1,mem a j) ∧ satisfies C hr (cut a j s)) ∧
      Executes step (path a) x (cut a true s) ∧ InClass C gTwo x ⟨gTwo,path a⟩ ∧
      charge (path a) = keys ∧ charge ((path a).append test) = keys ∧
      (∀ ε : NNReal, bill86 ε (path a) = 3 * ε) ∧
      (InClass C gTwo x ⟨gTwo,(path a).append test⟩ ↔ a = true) ∧
      (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(path a).append u⟩ ↔
        (∃ v, Executes step u (cut a true s) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo)) ∧
    ∃ z, Executes step ((path true).append test) x z ∧
      InClass C gTwo x ⟨gTwo,(path true).append test⟩ ∧ satisfies C hr z ∧
      (∀ ε : NNReal, bill86 ε ((path true).append test) = 3 * ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,((path true).append test).append u⟩ ↔
          (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x s
  obtain ⟨owner,member,word,ad,serve,_,_,write,_,carrier,keep,met,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  have capOk := ad.2
  rw [word] at capOk
  change calibration gTwo (charge Coupling.trial) ≤ cap C gTwo at capOk
  rw [Coupling.cost.2.1] at capOk
  have pay (w : Word Fr gTwo gTwo) (h : charge w = keys) (ε : NNReal) : bill86 ε w = 3 * ε := by
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [h, ServingMotion.exact_bill site, mul_comm]
  have fit (w : Word Fr gTwo gTwo) (h : charge w = keys) (z : Room)
      (e : Executes step w x z) : InClass C gTwo x ⟨gTwo,w⟩ := by
    refine ⟨⟨_,e⟩,?_⟩
    change calibration gTwo (charge w) ≤ cap C gTwo
    rw [h]
    exact capOk
  have runs (a : Bool) : Executes step (path a) x (cut a true s) := by
    apply (executes_append step Coupling.trial (twice a) _ _).mpr
    refine ⟨s,serve,?_⟩
    apply (executes_append step (segment a false) (segment a true) _ _).mpr
    exact ⟨_,(sampleRun a false s).1,(sampleRun a true (cut a false s)).1⟩
  refine ⟨owner,member,word,ad,serve,write,carrier,keep,met,Coupling.cost.2.1,free,?_,?_⟩
  · intro a
    refine ⟨(sampleRun a false s).1,(sampleRun a true (cut a false s)).1,
      taskBoth C hr s met a, runs a, fit _ (fullCost a) _ (runs a),
      fullCost a, checkedCost a, pay _ (fullCost a), ?_, ?_⟩
    · rw [Close124.fitsAfter C _ (runs a), fullCost, probe, Finset.union_eq_left.mpr testCost]
      exact and_iff_left capOk
    · intro t u
      rw [Close124.fitsAfter C _ (runs a), fullCost]
  · obtain ⟨z,e,ok⟩ := checked C hr s met
    have real := (executes_append step (path true) test x z).mpr ⟨_,runs true,e⟩
    refine ⟨z,real,fit _ (checkedCost true) z real,ok,pay _ (checkedCost true),?_⟩
    intro t u
    rw [Close124.fitsAfter C _ real, checkedCost]

/-- On these reached pairs, the same paid test agrees exactly with a
specific oriented observation of the full output tally. -/
theorem paidObservation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) :
    InClass C gTwo (start site b named83) ⟨gTwo,(path a).append test⟩ ↔
      0 < APFOriented.omult oppN (tallyN (outPair a)) (0,false,true) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,trials,_⟩ := named C hc hr b
  obtain ⟨_,_,_,_,_,_,_,_,iffTest,_⟩ := trials a
  rw [iffTest, familyAction]
  change (a = true) ↔
    0 < action _ (0,false,true) - action _ (0,true,false)
  rw [after, after]
  cases a <;> decide

end Seeker.Fiber220
