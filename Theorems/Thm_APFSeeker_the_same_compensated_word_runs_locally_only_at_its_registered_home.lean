/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_the_same_compensated_word_runs_locally_only_at_its_registered_home
title: Each isolated registration permits only its own home check and both tags
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: Each isolated registration permits only its own home check and both tags. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_registered_end_serves_both_homes_with_either_compensation

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.SourceCut146 (acquire response)
open Seeker.SourceJoin146 (start)
open Seeker.Price086 (bill86)

theorem onlyHere (a offered tag : Bool) :
    (∃ z, Executes step (kick offered tag) (ready (start a)) z) ↔ offered = a := by
  rw [guard]
  by_cases h : offered = a
  · subst offered
    exact iff_of_true ((SourceCut146.ownGuards (whereAt a) (whereAt a) a a).mpr ⟨rfl,rfl⟩).1 rfl
  · have ne : Split146.key offered ≠ Split146.key a := by
      cases offered <;> cases a <;> first | exact (h rfl).elim | decide
    change Function.update (occTwo (whereAt a)).1.1 (Split146.key a) true
      (Split146.key offered) = true ↔ _
    rw [Function.update_of_ne ne]
    exact iff_of_false (by change false = true → False; decide) h

theorem setupSubset (a tag : Bool) : charge setup ⊆ charge (kick a tag) := by
  rw [cost]
  intro x hx
  change x ∈ keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators (Held094.setWire94 base base))) ∪ ∅ at hx
  rw [Finset.union_empty] at hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  apply Finset.mem_insert_of_mem
  have h : i = 0 ∨ i = 1 := by
    exact (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) i
  rcases h with rfl | rfl <;> simp

theorem soloCost (a tag : Bool) :
    let w := ((acquire a (whereAt a) true).append setup).append (kick a tag)
    charge w = charge (kick a tag) ∧ calibration gTwo (charge w) = 3 := by
  intro w
  have sub : charge (acquire a (whereAt a) true) ⊆ charge (kick a tag) := by
    rw [SourceCut146.price,cost]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have eq : charge w = charge (kick a tag) := by
    unfold w
    rw [charge_append,charge_append,
      Finset.union_eq_right.mpr (Finset.union_subset sub (setupSubset a tag))]
  refine ⟨eq,?_⟩
  rw [eq,cost]
  have n : (insert (Split146.packetKey a) {inrE gTwo 0,inrE gTwo 1} : Finset (Rec gTwo)).card = 3 := by
    cases a <;> decide
  change (((_ : Finset (Rec gTwo)).card : Nat) : NNReal) = 3
  rw [n]
  norm_num

theorem soloTrial (C : NNReal) (hr : Respects C) (a tag : Bool) :
    let p := whereAt a
    let x := occTwo p
    let z := turned tag (ready (start a))
    let w := ((acquire a p true).append setup).append (kick a tag)
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    Executes step (kick a tag) (ready (start a)) z ∧
    Executes step w x z ∧ (∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C z) = true) ∧
    z.1 = (localEnd a tag).1 ∧
    (∀ ε, bill86 ε w = 3 * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 3 ≤ cap C gTwo) ∧
    ∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (charge w ∪ charge u) ≤ cap C gTwo := by
  intro p x z w
  obtain ⟨member,prep,_,_,_,bit,home,_,_,_⟩ := SourceCut146.actualOwnerWay C hr p a
  have k : Executes step (kick a tag) (ready (start a)) z := kickRuns a tag _ bit
  have ran : Executes step w x z := (executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,prep,(Held094.setMemory94 base base _).1⟩,k⟩
  have size : calibration gTwo (charge w) = 3 := (soloCost a tag).2
  refine ⟨member,k,ran,?_,rfl,?_,?_,fun u => Close124.fitsAfter C w ran u⟩
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val z = true
    rcases Finset.mem_insert.mp hd with h | h
    · subst d
      exact home
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have own : value (z.2.1 i) = true := by
        change value ((retag tag (ready (start a)).2).1 i) = true
        rw [retained]
        rfl
      change sideAt twoModulators.dims twoModulators.content i z.2 = true
      simp only [sideAt,own,Bool.true_or]
  · intro ε
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [size,mul_comm]
  · change ((∃ y, Executes step w x y) ∧ calibration gTwo (charge w) ≤ cap C gTwo) ↔ _
    rw [size,and_iff_right ⟨_,ran⟩]

end Seeker.Homes223
