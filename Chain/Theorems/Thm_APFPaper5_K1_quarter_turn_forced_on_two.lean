/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_quarter_turn_forced_on_two
title: On two distinctions, a step that keeps overlaps, moves a record by one opposition, and does not bring it back in two steps turns it all over in two steps; the record's two numbers then move as a quarter turn
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 18:56 HST ("These are almost all derivable"), item 14 of the
 list of 18:53 HST. Thm_APFPaper5_K1_hold_turns_one_over (turn_mixes_the_pair_of_step).
 Thm_APFB07_moves (the form of "moves" used in the rate proof: the record two steps on differs from the
 record now).
consumes_inputs: none.
statement: (square_neighbours) of the four records of two distinctions, those opposed to a given record on
 exactly one distinction are two, and they are opposite to each other. (quarter_turn_forced_on_two) let g keep
 the overlap of every two records of two distinctions, let v0 and g v0 be opposed on exactly one distinction,
 and let g (g v0) differ from v0; then g (g v0) is the opposite of v0.
 (two_distinctions_turn_from_three_facts) under the same three hypotheses, for every record x the overlap of
 g x with v0 is minus the overlap of x with g v0, and the overlap of g x with g v0 is the overlap of x with
 v0.
reading: on two distinctions "the double step turns the record all over" is not a separate assumption. It
 follows from: the step keeps overlaps; it moves one opposition at a time; two steps on, the record is not
 where it was.
not_claimed: the same for families of more than two distinctions (false in general); that such a step is
 admitted; that an interface is the two-component model.
-/
import Theorems.Thm_APFPaper5_K1_list_reduced

set_option autoImplicit false

namespace APFPaper5.K1

theorem square_neighbours (a b c d e f : Bool)
    (h1 : side a * side c + side b * side d = 0)
    (h2 : side e * side c + side f * side d = 0) :
    (e = a ∧ f = b) ∨ (e = !a ∧ f = !b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first
      | (exfalso; norm_num [side] at h1; done)
      | (exfalso; norm_num [side] at h2; done)
      | decide

theorem quarter_turn_forced_on_two (g : (Fin 2 → Bool) → Fin 2 → Bool)
    (hiso : ∀ x y : Fin 2 → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y)
    (v0 : Fin 2 → Bool) (hstep : overlapOn Finset.univ v0 (g v0) = 0)
    (hmoves : g (g v0) ≠ v0) : g (g v0) = opposite v0 := by
  have h2 : overlapOn Finset.univ (g (g v0)) (g v0) = 0 := by
    rw [hiso, overlap_comm]
    exact hstep
  unfold overlapOn at hstep h2
  rw [Fin.sum_univ_two] at hstep h2
  have two : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
  rcases square_neighbours (v0 0) (v0 1) (g v0 0) (g v0 1) (g (g v0) 0) (g (g v0) 1) hstep h2
    with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exfalso
    apply hmoves
    funext d
    rcases two d with rfl | rfl
    · exact e0
    · exact e1
  · funext d
    rcases two d with rfl | rfl
    · exact e0
    · exact e1

theorem two_distinctions_turn_from_three_facts (g : (Fin 2 → Bool) → Fin 2 → Bool)
    (hiso : ∀ x y : Fin 2 → Bool,
      overlapOn Finset.univ (g x) (g y) = overlapOn Finset.univ x y)
    (v0 : Fin 2 → Bool) (hstep : overlapOn Finset.univ v0 (g v0) = 0)
    (hmoves : g (g v0) ≠ v0) (x : Fin 2 → Bool) :
    overlapOn Finset.univ (g x) v0 = - overlapOn Finset.univ x (g v0) ∧
      overlapOn Finset.univ (g x) (g v0) = overlapOn Finset.univ x v0 := by
  have h := turn_mixes_the_pair_of_step g hiso v0
    (quarter_turn_forced_on_two g hiso v0 hstep hmoves) x
  exact ⟨h.1, h.2.1⟩

end APFPaper5.K1
