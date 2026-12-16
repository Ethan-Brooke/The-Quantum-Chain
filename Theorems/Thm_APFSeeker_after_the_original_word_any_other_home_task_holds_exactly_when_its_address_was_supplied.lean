/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_after_the_original_word_any_other_home_task_holds_exactly_when_its_address_was_supplied
title: The full task away from the center after the exact serving word tests the starting book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The full task away from the center after the exact serving word tests the starting book. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_input_field_allows_a_word_to_serve_two_adjacent_fresh_home_tasks

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

theorem keeperTask (C : NNReal) (hr : Respects C) (p : V3) (s : Room) :
    servedAt C hr p (ServingMotion.finish s) ↔ s.1.1 (pairKey p) = true := by
  refine ⟨fun h => needsBook (s := ServingMotion.finish s) h,?_⟩
  intro book t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (ServingMotion.finish s) = true
  rcases Finset.mem_insert.mp hd with e | h
  · subst d
    exact book
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ServingMotion.finish_side _ _

theorem serviceBook {x z : Room} (go : Executes step Coupling.trial x z)
    (C : NNReal) (hr : Respects C) (p : V3) :
    servedAt C hr p z ↔ p = site ∨ x.1.1 (pairKey p) = true := by
  obtain ⟨a,pre,_,⟨_,rfl⟩,keep⟩ :=
    (executes_append step Coupling.motion (writeServe site) x z).mp go
  obtain ⟨_,rfl⟩ := (ServingMotion.executes_iff site _ _).mp keep
  rw [keeperTask]
  have book : a.1.1 = x.1.1 := by
    obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,eq⟩ := pre
    subst a
    rfl
  change Function.update a.1.1 (pairKey site) true (pairKey p) = true ↔ _
  rw [book]
  by_cases h : p = site
  · subst p
    simp
  · have ne : pairKey p ≠ pairKey site := by
      simp [pairKey,TiedGrid.pairRec,h]
    simp [Function.update_of_ne ne,h]

theorem exactOriginal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    Complete C hr b Coupling.trial (flatFinish named83) ∧
    ∀ p, servedAt C hr p (flatFinish named83) ↔ p = site := by
  have h := Seeker.Neighbors199.original C hc hr b
  have c := h.2.2.2
  refine ⟨h.1,c,fun p => ?_⟩
  rw [serviceBook c.1]
  exact or_iff_left (by change ¬ false = true; decide)

end Seeker.Clock200
