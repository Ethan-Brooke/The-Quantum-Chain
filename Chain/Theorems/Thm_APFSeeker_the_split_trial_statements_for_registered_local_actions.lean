/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_split_trial_statements_for_registered_local_actions
title: Split trial in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitTrial146.lean and its original source and build records.
statement: Establishes split trial results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSplitTrialForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote closed extra checked)

open Seeker.Return (cls)

namespace Seeker.Split146

theorem runGet (r : Room) (axis : Bool) (h : runs (make axis) r) :
    Executes step (get axis) r (gain axis r) := by
  refine ⟨_,⟨h,rfl⟩,_,⟨?_,rfl⟩,rfl⟩
  change Function.update r.1.1 (key axis) true (key axis) = true
  exact Function.update_self ..

theorem runPair (m : Seeker.Contact.Memory) (first : Bool) :
    Executes step ((get first).append (get (!first))) (pre m) (endpoint m) := by
  obtain ⟨a,b⟩ := guardBoth m first
  have eq : gain (!first) (gain first (pre m)) = endpoint m := by
    cases first
    · exact projectionsCommute _
    · rfl
  rw [←eq]
  exact (executes_append step _ _ _ _).2 ⟨_,runGet _ _ a,runGet _ _ b⟩

theorem fieldTasks (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory)
    (p : V3) (hp : p = site ∨ p = remote) :
    ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C (endpoint m)) = true := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (endpoint m) = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    rcases hp with rfl | rfl
    · exact (homeBits m).1
    · exact (homeBits m).2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ServingMotion.finish_side _ i

theorem blank (m : Seeker.Contact.Memory) (axis : Bool) : (pre m).1.1 (key axis) = false := by
  change Function.update (TwoHomes145.arrived (Derivation.flatFinish m)).1.1 (pairKey remote) true
    (key axis) = false
  rw [Function.update_of_ne (by intro e; cases e)]
  cases axis <;> rfl

theorem chargeGet (axis : Bool) : charge (get axis) = {packetKey axis} := by
  simp [get,make,check,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE,packetKey,key]

theorem chargeHistory (first : Bool) : charge (history first) = spent := by
  unfold history flight spent
  simp only [charge_append, FieldLap130.cost,Finset.union_empty,TwoHomes145.rereadKeys,chargeGet]
  cases first <;> simp [Finset.union_comm,Finset.insert_comm]

theorem size : calibration gTwo spent = 6 := by
  have fresh (axis : Bool) : packetKey axis ∉ insert extra keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    cases axis <;> decide
  have a : packetKey true ∉ insert (packetKey false) (insert extra keys) := by
    simpa [show packetKey true ≠ packetKey false by decide] using fresh true
  have n := TwoHomes145.size
  change (((insert extra keys).card : Nat) : NNReal) = 4 at n
  change (((insert (packetKey true) (insert (packetKey false) (insert extra keys))).card : Nat) : NNReal) = 6
  rw [Finset.card_insert_of_notMem a, Finset.card_insert_of_notMem (fresh false)]
  push_cast
  rw [n]
  norm_num

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Seeker.Contact.Memory) (first : Bool) :
    let x := FirstPairRecord.start site b m
    let z := endpoint m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 x (Derivation.flatFinish m) ∧
    InClass C gTwo x Derivation.sameWord.val ∧
    Executes step (history first) x z ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (cls C z) = true) ∧
    charge (history first) = spent ∧ (∀ ε, Price086.bill86 ε (history first) = 6*ε) ∧
    (InClass C gTwo x ⟨gTwo,history first⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(history first).append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro x z
  obtain ⟨old,new,member,serves,ad,_,_,_,_,_,_,_,_,_⟩ := TwoHomes145.twoHomes C hc hr b m
  have before := (TwoHomes145.observed C hc hr b m).1
  have moved : Executes step flight (closed m) (pre m) :=
    (executes_append step _ _ _ _).2 ⟨_,FieldLap130.run true _,FieldLap130.run true _⟩
  obtain ⟨v,a,d⟩ := (executes_append step _ _ _ _).1 (runPair m first)
  have total : Executes step (history first) x z := (executes_append step _ _ _ _).2
    ⟨v,(executes_append step _ _ _ _).2 ⟨_,(executes_append step _ _ _ _).2 ⟨_,before,moved⟩,a⟩,d⟩
  refine ⟨old,new,member,serves,ad,total,fieldTasks C hr m,chargeHistory first,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (history first)) = _
    rw [chargeHistory,size,mul_comm]
  · change ((∃ t, Executes step (history first) x t) ∧ calibration gTwo (charge (history first)) ≤ _) ↔ _
    rw [chargeHistory,size,and_iff_right ⟨_,total⟩]
  · intro j u
    simpa only [chargeHistory] using Close124.fitsAfter C (history first) total u

end Seeker.Split146
