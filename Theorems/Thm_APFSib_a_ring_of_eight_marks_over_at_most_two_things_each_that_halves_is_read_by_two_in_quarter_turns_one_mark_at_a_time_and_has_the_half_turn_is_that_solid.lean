/-
name: APFSib_a_ring_of_eight_marks_over_at_most_two_things_each_that_halves_is_read_by_two_in_quarter_turns_one_mark_at_a_time_and_has_the_half_turn_is_that_solid
title: A ring of eight marks, each over at most two things, that halves, is read by two marks in quarter turns, turns one mark at a time and has the half turn, is that solid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 21:28 Pacific (MSG Sib 655); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On the ledger's own wiring of E4, joined marks are the edges of the solid.
 2. Take any ring of eight marks, each a cross over at most two things (the knock counted), that halves, whose four held states two
    marks read in quarter turns, with at most one mark turned at a time, and with a renaming that keeps its wiring and takes the first
    held state to the third. Up to a renaming, its marks and joins are the corners and edges of that solid.
note: The conditions are row 1538's, and the reach is no wider: eight marks, and those conditions. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhenTwoMarksOfARingAreJoined
import Theorems.Thm_APFSib_the_eight_marks_of_E4_and_their_joins_are_a_tetrahedron_with_two_corners_cut_off_its_two_mirrors_turn_every_arrow_about_and_the_ring_turned_about_counts_the_other_way
import Definitions.Def_APFSib_TheSolidOfTheRingOfEightItsCornersEdgesFacesMirrorsAndTheRingTurnedAbout

set_option autoImplicit false

namespace APFSib.Solid

open APFSib.EightMarks

theorem e4_is_the_solid : ∀ i j, JoinedIn e4Net i j ↔ IsEdge (corner i) (corner j) := by decide +kernel

/-- Take any ring of eight marks, each a cross over at most two things. Suppose that it halves (A), that two marks
read its four held states (B), in quarter turns (Q), that one mark turns at a time (C), and that some renaming keeps
its wiring and takes the first held state to the third (record 201). Then its marks and joins are the corners and
edges of a tetrahedron with two corners cut off. -/
theorem what_the_chain_asks_of_a_ring_gives_this_solid (w : Net 8) (hcard : ∀ i, (w i).card ≤ 2)
    (h : Fin 4 → Fin 8 → Bool) (p q : Fin 8) (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (hC : OneAtATime w h)
    (hσ : ∃ σ : Equiv.Perm (Fin 8),
      (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i) :
    ∃ τ : Equiv.Perm (Fin 8), ∀ i j, JoinedIn w i j ↔ IsEdge (corner (τ i)) (corner (τ j)) := by
  obtain ⟨τ, hτ⟩ := e4_is_the_only_eight_with_the_first_and_third_alike w hcard h p q hA hB hQ hC hσ
  refine ⟨τ, fun i j => ?_⟩
  have key : ∀ i j, some (τ j) ∈ e4Net (τ i) ↔ some j ∈ w i := fun i j => by
    rw [← hτ]
    change some (τ j) ∈ (w (τ.symm (τ i))).map (Equiv.optionCongr τ).toEmbedding ↔ _
    simp [Equiv.optionCongr]
  rw [← e4_is_the_solid, JoinedIn, JoinedIn, key, key]

end APFSib.Solid
