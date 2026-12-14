/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 132
name: APFSeeker_the_original_one_place_knock_turns_only_its_held_ring_number
title: The original one-place knock turns only its held ring's number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 132. Paper 1 Supplement v9.28, Paper 5 Supplement v7.33; original modulator projections, Domain089 and row 570.
statement: Reading the full native knock gives row 570's knocked context and singleton family. The chosen held ring's number is multiplied by i and the other ring's number is preserved.
-/
import Definitions.Def_APFSeeker_TheOriginalFullOnePlaceKnockOnTheSettledReceiver
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map

set_option autoImplicit false
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89 family89)
open APFMark.Inside (readsCell firstOf secondOf knockFirst knockSecond a_knock_given_the_cell_reads_as_the_archives_knock)
open APFMark.Wired
open APFPaper5.K1.SideAndRing (held knock)
open APFOccupant.AnyRings APFOccupant.RingWords Matrix

namespace Seeker.Knock132

/-- Both readings come from the same raw memory, before and after the selected wire. -/
theorem contextAction (k : Fin 2) (m : Memory) :
    context89 (afterMem k m) = knockAtCtx k (context89 m) := by
  have h₀ := a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part m
  have h₁ := a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part m
  funext j
  fin_cases k <;> fin_cases j
  · change readsCell (firstOf (knockFirst m)) = knock (readsCell (firstOf m))
    rw [h₀.1, a_knock_given_the_cell_reads_as_the_archives_knock]
  · change readsCell (secondOf (knockFirst m)) = readsCell (secondOf m)
    exact congrArg readsCell h₀.2
  · change readsCell (firstOf (knockSecond m)) = readsCell (firstOf m)
    exact congrArg readsCell h₁.2
  · change readsCell (secondOf (knockSecond m)) = knock (readsCell (secondOf m))
    rw [h₁.1, a_knock_given_the_cell_reads_as_the_archives_knock]

theorem familyAction (k : Fin 2) (m : Memory) :
    family89 (afterMem k m) = (family89 m).map (knockAtCtx k) := by
  change [context89 (afterMem k m)] = [knockAtCtx k (context89 m)]
  rw [contextAction]

/-- The actual post-knock family supplies exactly the argument of row 570. -/
theorem action (k : Fin 2) (m : Memory) (h : held (context89 m k)) :
    toCN (numN (tallyN (family89 (afterMem k m)))) =
      D k *ᵥ toCN (numN (tallyN (family89 m))) := by
  rw [familyAction]
  apply knocking_a_ring_is_D
  intro c hc
  obtain rfl : c = context89 m := by simpa [family89] using hc
  exact h

theorem coordinates (k : Fin 2) (m : Memory) (h : held (context89 m k)) :
    toCN (numN (tallyN (family89 (afterMem k m)))) k =
        Complex.I * toCN (numN (tallyN (family89 m))) k ∧
      ∀ j : Fin 2, j ≠ k → toCN (numN (tallyN (family89 (afterMem k m)))) j =
        toCN (numN (tallyN (family89 m))) j := by
  rw [action k m h, D_acts]
  constructor
  · simp [toCN, iG_coe]
  · intro j hj
    simp [toCN, Function.update_of_ne hj]

/-- A single original two-ring context counts one pair of Boolean outputs on each ring. -/
theorem number_ne_zero (k : Fin 2) (m : Memory) :
    toCN (numN (tallyN (family89 m))) k ≠ 0 := by
  intro hz
  have hg := GaussianInt.toComplex_eq_zero.mp hz
  have hr := (numN_parts (tallyN (family89 m)) k).1
  rw [hg] at hr
  cases h3 : (context89 m k).2 3 <;> cases h7 : (context89 m k).2 7 <;>
    simp [family89, tallyN, waysN, h3, h7] at hr

theorem chosen_changes (k : Fin 2) (m : Memory) (h : held (context89 m k)) :
    toCN (numN (tallyN (family89 (afterMem k m)))) k ≠
      toCN (numN (tallyN (family89 m))) k := by
  intro he
  have hp : (Complex.I - 1) * toCN (numN (tallyN (family89 m))) k = 0 := by
    rw [sub_mul, one_mul, ← (coordinates k m h).1, he, sub_self]
  rcases mul_eq_zero.mp hp with hi | hz
  · have him := congrArg Complex.im (sub_eq_zero.mp hi)
    simp at him
  · exact number_ne_zero k m hz

end Seeker.Knock132
