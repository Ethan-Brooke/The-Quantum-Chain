/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_the_epsilon_link_record_106_follows_where_each_held_ring_is_a_distinction_of_its_context_and_these_fit_its_capacity_together_and_not_from_the_bound_on_what_is_drawn
title: The epsilon link. Record 106 follows where each held ring is a distinction of its context and the
 context's distinctions fit its capacity together; it does not follow from the bound on what is drawn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:21 Pacific: "proceeed - lets do both of them\",
 to this seat's Next line: set B06's bound against a held mark, and either derive the ruling of 4 December
 from it or build the world where it fails. A direction; not a ruling. Read for it: FOUNDATION_INPUTS revision
 2026-11-28.1, B04, B06 and the basement block, and the terms of B06's amendment of 16 November ("The occupant
 is everything; its distinctions are everything its context distinguishes, the list of B02."); the builder's
 record 106; his world of marks with anything inside (26 November), its definition file and the statements
 of its Parts 5 and 8: there the capacity of a context is the number of its places, every family costs no
 more than the capacity, and the declared forms are met whatever is drawn inside the marks.
status: PROVED. Both statements are arithmetic on named hypotheses. They are not said of a world of the six
 inputs. Statement 1 carries two sentences as hypotheses; neither is derived here. No definition is added.
statement: in words.
 1. Where each held ring of a context is a distinction of that context, no two the same, and the context's
    distinctions, at epsilon each, fit its capacity together, the held rings are at most capacity over
    epsilon.
 2. Control: where only the drawn distinctions are set against the capacity, the bound is met with any
    number of distinctions not drawn.
note: What it shows. Record 106 (each held way uses epsilon of its context's capacity) comes to two
 sentences. The first is the basement's own, read with this seat's file of today: a held state is a mark
 that re-enters, and a held ring is one mark. The second is about capacity: that the bound is said of all
 the distinctions of a context together, drawn or not. With both, record 106 follows (statement 1). The
 second is what B06 as worded does not give: its bound is said of the family the occupant draws (statement
 2). In the builder's world of marks the second holds by how the world is supplied: capacity is the number
 of places. WHAT IT DOES NOT SHOW. That either sentence follows from the six inputs. That a world of the
 six inputs fails record 106: the builder's world of marks meets the declared forms whatever is drawn
 inside a mark, so two rings inside one mark are not shut out there, but that is read off his statements and
 not typed here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheEpsilonLink

/-- **1. Where each held ring of a context is a distinction of that context, no two the same, and the
context's distinctions, at epsilon each, fit its capacity together, the held rings are at most capacity
over epsilon.** -/
theorem where_each_held_ring_is_a_distinction_of_its_context_no_two_the_same_and_the_contexts_distinctions_at_epsilon_each_fit_its_capacity_together_the_held_rings_are_at_most_capacity_over_epsilon
    {D R : Type*} [Fintype D] [Fintype R] (on : R → D) (hon : Function.Injective on)
    (cap eps : ℕ) (heps : 0 < eps) (hfit : Fintype.card D * eps ≤ cap) :
    Fintype.card R ≤ cap / eps :=
  (Nat.le_div_iff_mul_le heps).mpr
    (le_trans (Nat.mul_le_mul_right eps (Fintype.card_le_of_injective on hon)) hfit)

/-- **2. Control: where only the drawn distinctions are set against the capacity, the bound is met with any
number of distinctions not drawn.** -/
theorem control_where_only_the_drawn_distinctions_are_set_against_the_capacity_the_bound_is_met_with_any_number_not_drawn
    (cap eps N : ℕ) :
    ∃ drawn : Finset (Fin N), drawn.card * eps ≤ cap ∧ (Finset.univ \ drawn).card = N := by
  refine ⟨∅, by simp, by simp⟩

end APFSib.TheEpsilonLink
