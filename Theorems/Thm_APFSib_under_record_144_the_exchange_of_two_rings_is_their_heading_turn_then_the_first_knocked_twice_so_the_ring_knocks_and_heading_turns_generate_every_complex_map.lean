/-
APF Foundation Ledger — theorem node (Sib, K2 pass 7, 2026-12-10; not gated, not reviewed)
name: APFSib_under_record_144_the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice_so_the_ring_knocks_and_heading_turns_generate_every_complex_map
title: Under record 144, the exchange of two rings is their heading turn then the first ring knocked twice, so the ring knocks and heading turns generate every complex map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-10 21:31 ("Derive 1 and 2"): derive the exchange of rings, which no ruling
 names as a move. Record 144: "The occupant may turn its own headings, and re-enter one ring alone." Built on the
 master's D, P, Gen and the_ring_words_generate_every_complex_map, and on the heading turn's definition file.
status: PROVED (standard axioms). On the place's number on n held rings.
statement: (1) On two rings the heading turn of rings 0 and 1 is the master's turn of headings, !![0, -1; 1, 0].
 (2) For any two different rings, their exchange is their heading turn followed by the first ring knocked twice.
 (3) So every exchange of rings, by any permutation, is in the real algebra of the one-ring knocks and heading
 turns. (4) That algebra is every complex map.
note: The exchange of rings leaves the list of moves to be ruled: record 144's two halves, the heading turn and
 one ring knocked alone, give it. The heading turn is read of any two rings of a context; that "its own
 headings" covers any two of its rings is this seat's reading of record 144.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate
import Mathlib.GroupTheory.Perm.Sign
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map

set_option autoImplicit false

namespace APFSib.HeadingTurn

open APFOccupant.RingWords Matrix Complex

variable {n : ℕ}

/-- **1.** On two rings the heading turn of rings 0 and 1 is the master's turn of headings. -/
theorem the_heading_turn_of_rings_0_and_1_is_the_turn_of_headings :
    headTurn (0 : Fin 2) 1 = !![0, -1; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [headTurn]

/-- **2. The exchange of two rings is their heading turn, then the first ring knocked twice.** -/
theorem the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice
    (j k : Fin n) (hjk : j ≠ k) : P (Equiv.swap j k) = D j * D j * headTurn j k := by
  ext a b
  simp only [D, diagonal_mul_diagonal, diagonal_mul, headTurn, of_apply, P]
  by_cases haj : a = j
  · subst haj
    by_cases hb : b = k
    · subst hb; simp
    · simp [hb, Equiv.swap_apply_left]
      intro h; exact absurd h hjk
  · by_cases hak : a = k
    · subst hak
      by_cases hb : b = j
      · subst hb; simp [haj]
      · simp [hb, haj, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne haj hak]
      by_cases hab : a = b
      · subst hab; simp [haj, hak]
      · simp [haj, hak, hab]
        exact fun h => hab h.symm

lemma P_mul (σ τ : Equiv.Perm (Fin n)) : P σ * P τ = P (τ * σ) := by
  ext a b
  simp only [P, mul_apply, of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ a)]
  · by_cases h : b = τ (σ a) <;> simp [h]
  · intro c _ hc; simp [hc]
  · simp

lemma P_one : P (1 : Equiv.Perm (Fin n)) = 1 := by
  ext a b; simp [P, one_apply, eq_comm]

lemma D_memH (k : Fin n) : D k ∈ HGen n := Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)
lemma H_memH (j k : Fin n) : headTurn j k ∈ HGen n := Algebra.subset_adjoin (Or.inr ⟨(j, k), rfl⟩)

lemma swap_memH (j k : Fin n) : P (Equiv.swap j k) ∈ HGen n := by
  by_cases hjk : j = k
  · subst hjk; rw [Equiv.swap_self]
    have : P (Equiv.refl (Fin n)) = 1 := P_one
    rw [this]; exact Subalgebra.one_mem _
  · rw [the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice j k hjk]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (D_memH j) (D_memH j)) (H_memH j k)

/-- **3.** Every exchange of rings is in the algebra of the ring knocks and heading turns. -/
theorem every_exchange_of_rings_is_in_the_algebra_of_knocks_and_heading_turns (σ : Equiv.Perm (Fin n)) :
    P σ ∈ HGen n := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [P_one]; exact Subalgebra.one_mem _
  | swap_mul f x y _ ih =>
    rw [← P_mul]
    exact Subalgebra.mul_mem _ ih (swap_memH x y)

/-- **4.** So the ring knocks and heading turns alone generate every complex map: no exchange of rings need be
ruled as a move of its own. -/
theorem the_knocks_and_heading_turns_generate_every_complex_map : HGen n = ⊤ := by
  rw [eq_top_iff, ← the_ring_words_generate_every_complex_map]
  apply Algebra.adjoin_le
  rintro M (⟨k, rfl⟩ | ⟨σ, rfl⟩)
  · exact D_memH k
  · exact every_exchange_of_rings_is_in_the_algebra_of_knocks_and_heading_turns σ

end APFSib.HeadingTurn
