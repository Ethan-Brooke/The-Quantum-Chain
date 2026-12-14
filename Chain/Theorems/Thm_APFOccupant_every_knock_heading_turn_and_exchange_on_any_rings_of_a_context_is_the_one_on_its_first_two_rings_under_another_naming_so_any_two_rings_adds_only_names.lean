/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_every_knock_heading_turn_and_exchange_on_any_rings_of_a_context_is_the_one_on_its_first_two_rings_under_another_naming_so_any_two_rings_adds_only_names
title: Every knock, heading turn and exchange on any rings of a context is the one on its first two rings under
 another naming, so "any two rings" adds only names
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-12 12:23 Pacific: "derive the last piece - or if its a def then tee it up
 as one". The last piece: whether taking the round on any two rings of a context is the calculus's own (NOTE pass
 626 §3; record 147's question). Drawn on: the ring words' D and P; Sib's headTurn; record 144 (the occupant's own
 headings) and record 168 (any two rings of a context).
status: PROVED as stated. Nothing is derived from the inputs beyond what is stated.
statement: on a context of m + 2 rings, read a matrix under another naming of the rings by a permutation tau
 (the entry at a, b is the old entry at tau a, tau b).
 1. For any two distinct rings j and k there is a naming that calls j the first ring and k the second.
 2. Knocking ring k is knocking the first ring, under any naming that calls k the first.
 3. The heading turn of rings j and k is the heading turn of the first two rings, under any naming that calls j
    the first and k the second.
 4. The exchange of rings j and k is the exchange of the first two rings, under such a naming.
 5. So every knock, heading turn and exchange on any rings of the context is the one on its first ring or its
    first two rings, under some naming of the rings.
note: What it shows: record 168's "any two rings of a context" adds to record 144's "its own headings" nothing but
 a naming of the rings. Whether a naming is free, that is, whether the rings of a context carry no names of their
 own, is not derived here: it is teed up as a definition (TEE_UP of 12:27).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFOccupant.MovesUnderNaming

open APFOccupant.RingWords APFSib.HeadingTurn Matrix

variable {m : ℕ}

/-- 1. For any two distinct rings there is a naming that calls them the first and the second. -/
theorem any_two_rings_can_be_named_the_first_two (j k : Fin (m + 2)) (hjk : j ≠ k) :
    ∃ τ : Equiv.Perm (Fin (m + 2)), τ j = 0 ∧ τ k = 1 := by
  have hk0 : Equiv.swap j 0 k ≠ 0 := by
    intro h
    have := congrArg (Equiv.swap j 0) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact hjk this.symm
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  refine ⟨(Equiv.swap j 0).trans (Equiv.swap (Equiv.swap j 0 k) 1), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hk0) h01
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- 2. Knocking ring k is knocking the first ring, under a naming that calls k the first. -/
theorem knocking_a_ring_is_knocking_the_first_under_another_naming (k : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 2))) (hτ : τ k = 0) :
    D k = (D 0).submatrix τ τ := by
  have e0 : ∀ x, τ x = 0 ↔ x = k := fun x => ⟨fun h => τ.injective (h.trans hτ.symm), fun h => h ▸ hτ⟩
  ext a b
  simp only [D, submatrix_apply, diagonal_apply, τ.injective.eq_iff]
  by_cases hab : a = b
  · subst hab
    by_cases hak : a = k
    · subst hak; simp [hτ]
    · have : τ a ≠ 0 := fun h => hak ((e0 a).1 h)
      simp [Function.update_of_ne hak, Function.update_of_ne this]
  · simp [hab]

/-- 3. The heading turn of rings j and k is the heading turn of the first two rings, under a naming that calls j
the first and k the second. -/
theorem the_heading_turn_of_two_rings_is_that_of_the_first_two_under_another_naming (j k : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 2))) (hj : τ j = 0) (hk : τ k = 1) :
    headTurn j k = (headTurn 0 1).submatrix τ τ := by
  have e0 : ∀ x, τ x = 0 ↔ x = j := fun x => ⟨fun h => τ.injective (h.trans hj.symm), fun h => h ▸ hj⟩
  have e1 : ∀ x, τ x = 1 ↔ x = k := fun x => ⟨fun h => τ.injective (h.trans hk.symm), fun h => h ▸ hk⟩
  ext a b
  simp only [headTurn, of_apply, submatrix_apply, ne_eq, e0, e1, τ.injective.eq_iff]

/-- 4. The exchange of rings j and k is the exchange of the first two rings, under such a naming. -/
theorem the_exchange_of_two_rings_is_that_of_the_first_two_under_another_naming (j k : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 2))) (hj : τ j = 0) (hk : τ k = 1) :
    P (Equiv.swap j k) = (P (Equiv.swap 0 1)).submatrix τ τ := by
  have hjk : j ≠ k := fun h => by
    have := hj.symm.trans (h ▸ hk)
    simp at this
  ext a b
  simp only [P, of_apply, submatrix_apply]
  by_cases haj : a = j
  · subst haj
    rw [hj, Equiv.swap_apply_left, Equiv.swap_apply_left]
    exact if_congr ⟨fun h => h ▸ hk, fun h => τ.injective (h.trans hk.symm)⟩ rfl rfl
  · by_cases hak : a = k
    · subst hak
      rw [hk, Equiv.swap_apply_right, Equiv.swap_apply_right]
      exact if_congr ⟨fun h => h ▸ hj, fun h => τ.injective (h.trans hj.symm)⟩ rfl rfl
    · have h0 : τ a ≠ 0 := fun h => haj (τ.injective (h.trans hj.symm))
      have h1 : τ a ≠ 1 := fun h => hak (τ.injective (h.trans hk.symm))
      rw [Equiv.swap_apply_of_ne_of_ne haj hak, Equiv.swap_apply_of_ne_of_ne h0 h1]
      exact if_congr τ.injective.eq_iff.symm rfl rfl

/-- 5. So every knock, heading turn and exchange on any rings of the context is the one on its first ring or first
two rings, under some naming. -/
theorem every_move_on_any_rings_is_one_on_the_first_two_under_some_naming (j k : Fin (m + 2)) (hjk : j ≠ k) :
    (∃ τ : Equiv.Perm (Fin (m + 2)), D j = (D 0).submatrix τ τ) ∧
    (∃ τ : Equiv.Perm (Fin (m + 2)),
      headTurn j k = (headTurn 0 1).submatrix τ τ ∧ P (Equiv.swap j k) = (P (Equiv.swap 0 1)).submatrix τ τ) := by
  obtain ⟨τ, hj, hk⟩ := any_two_rings_can_be_named_the_first_two j k hjk
  exact ⟨⟨τ, knocking_a_ring_is_knocking_the_first_under_another_naming j τ hj⟩,
    ⟨τ, the_heading_turn_of_two_rings_is_that_of_the_first_two_under_another_naming j k τ hj hk,
      the_exchange_of_two_rings_is_that_of_the_first_two_under_another_naming j k τ hj hk⟩⟩

end APFOccupant.MovesUnderNaming
