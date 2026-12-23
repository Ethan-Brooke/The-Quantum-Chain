/-
name: APFBuilder_a_reading_of_held_rings_the_common_knock_does_not_change_is_the_reading_against_one_ring_and_on_one_ring_alone_nothing_is_read
title: A reading of held rings that the common knock does not change is the reading against one ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 15:28 Pacific, to session EthanBrooke-01WrrBvu: "Next let's finish k1". Builder 588.
status: PROVED (standard axioms).
statement: in words.
 1. Ring 0 comes to its first state after some number of common knocks.
 2. A reading of rings 1 to n that the common knock does not change, and that is the outputs themselves when ring 0 is at
    its first state, is the reading against ring 0.
 3. On a context of one held ring, a reading that the common knock does not change is the same at all four held states.
note: It says how much of row 3760's reading is a choice: which ring is read against, and nothing else. It does not show
 that a spare ring is there to be read against (P5 gives none), nor that the relative readings are tested tasks of the
 original family (Auditor 249). K1 stays open.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_K1_on_held_rings_from_B06s_proposed_form_where_the_holds_keep_K1s_table_it_is_a_positive_multiple_of_the_occupants_score_and_meets_K1s_typed_hypotheses

set_option autoImplicit false

namespace APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach

variable {n : ℕ}

/-- Ring 0 comes to its first state after some number of common knocks. -/
theorem some_common_knocks_bring_a_ring_to_its_first_state (o : Outs (n + 1)) :
    ∃ m : ℕ, (cknock^[m] o) (0, false) = false ∧ (cknock^[m] o) (0, true) = false := by
  cases h0 : o (0, false) <;> cases h1 : o (0, true)
  · exact ⟨0, by simp [h0, h1]⟩
  · exact ⟨1, by simp [cknock, h0, h1]⟩
  · exact ⟨3, by simp [Function.iterate_succ, cknock, h0, h1]⟩
  · exact ⟨2, by simp [Function.iterate_succ, cknock, h0, h1]⟩

/-- **The reading is forced.** A reading of rings 1 to `n` that the common knock does not change, and that is the
outputs themselves when ring 0 is at its first state, is the reading against ring 0. -/
theorem a_reading_the_common_knock_does_not_change_is_the_reading_against_one_ring (f : Outs (n + 1) → Outs n)
    (hc : ∀ o, f (cknock o) = f o)
    (h0 : ∀ o, o (0, false) = false → o (0, true) = false → ∀ p : Fin n × Bool, f o p = o (p.1.succ, p.2)) :
    f = readAgainst := by
  funext o
  obtain ⟨m, h1, h2⟩ := some_common_knocks_bring_a_ring_to_its_first_state o
  have it : ∀ (g : Outs (n + 1) → Outs n), (∀ o, g (cknock o) = g o) → ∀ m o, g (cknock^[m] o) = g o := by
    intro g hg m
    induction m with
    | zero => intro o; rfl
    | succ m ih => intro o; rw [Function.iterate_succ, Function.comp, ih, hg]
  rw [← it f hc m o, ← it readAgainst (fun o => (read_against_one_more_ring_the_common_knock_changes_nothing o).1) m o]
  funext p
  rw [h0 _ h1 h2, (read_against_one_more_ring_the_common_knock_changes_nothing _).2.2 h1 h2]

/-- **On one ring alone nothing is read.** A reading of a context of one held ring that the common knock does not change
is the same at all four of its held states. -/
theorem on_one_ring_alone_a_reading_the_common_knock_does_not_change_is_constant {α : Type*} (f : Outs 1 → α)
    (hc : ∀ o, f (cknock o) = f o) (o o' : Outs 1) : f o = f o' := by
  have ext1 : ∀ u v : Outs 1, u (0, false) = v (0, false) → u (0, true) = v (0, true) → u = v := by
    intro u v h h'
    funext p; obtain ⟨r, x⟩ := p
    obtain rfl : r = 0 := Subsingleton.elim _ _
    cases x <;> assumption
  have key : ∀ u : Outs 1, f u = f fun _ => false := by
    intro u
    obtain ⟨m, h1, h2⟩ := some_common_knocks_bring_a_ring_to_its_first_state (n := 0) u
    have it : ∀ m u, f (cknock^[m] u) = f u := by
      intro m
      induction m with
      | zero => intro o; rfl
      | succ m ih => intro o; rw [Function.iterate_succ, Function.comp, ih, hc]
    rw [← it m u]
    exact congrArg f (ext1 _ _ h1 h2)
  rw [key o, key o']

end APFBuilder.K1OnHeldRings
