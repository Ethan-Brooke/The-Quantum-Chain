/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_counted_source_statements_for_held_ring_and_original_service
title: Counted source in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, CountedSource138.lean and its original source and build records.
statement: Apply the count's canonical choice on the same admitted service and the same raw memory.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Theorems.Thm_APFOccupant_a_pair_of_marks_tells_a_held_rings_four_states_apart_exactly_when_it_takes_one_of_marks_2_and_3_and_one_of_marks_6_and_7_so_its_ways_are_forced_up_to_crossing

set_option autoImplicit false

namespace Seeker.CountedSource138

open APFPaper5.K1.SideAndRing (held knock)

open APFOccupant.HeldRing

open APFOccupant.RingWords (knockAtCtx)

open Seeker.Domain089 (context89 afterService89)

open Seeker.Pair083 (named83)

private theorem heldTurnChanges {z : APFPaper5.K1.SideAndRing.St} (h : held z) : knock z ≠ z := by
  rcases (held_iff z).mp h with rfl | rfl | rfl | rfl <;> decide

/-- The observable is robust to every choice of coordinate marks permitted by row 881.
    At least one of the two marks used to distinguish held states changes on this trial. -/
theorem changed (m : Contact.Memory) (k : Fin 2) (hs : ∀ j, held (context89 m j))
    (i j : Fin 8)
    (coordinates : ((i = 2 ∨ i = 3) ∧ (j = 6 ∨ j = 7)) ∨
                   ((i = 6 ∨ i = 7) ∧ (j = 2 ∨ j = 3))) :
    (context89 (Knock132.afterMem k m) k).2 i ≠ (context89 m k).2 i ∨
    (context89 (Knock132.afterMem k m) k).2 j ≠ (context89 m k).2 j := by
  have afterEq : context89 (Knock132.afterMem k m) k = knock (context89 m k) := by
    rw [Knock132.contextAction]
    simp [knockAtCtx]
  by_contra! same
  have eq := (a_pair_of_marks_tells_the_held_states_apart_iff i j).mpr coordinates
    _ _ (Knock132.heldAfter k m hs k) (hs k) same.1 same.2
  exact heldTurnChanges (hs k) (afterEq.symm.trans eq)

/-- Apply the count's canonical choice on the same admitted service and the same raw memory. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C) (b : Bool) (k : Fin 2) :
    let s := afterService89 named83
    HeldGrid138.OriginalRun C hr b k ∧
      ((context89 (Knock132.afterMem k s.2) k).2 3 ≠ (context89 s.2 k).2 3 ∨
       (context89 (Knock132.afterMem k s.2) k).2 7 ≠ (context89 s.2 k).2 7) := by
  intro s
  have run := Knock132.named C hc hr b k
  refine ⟨run, ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,both,_⟩ := run
  exact changed s.2 k both 3 7 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩)

end Seeker.CountedSource138
