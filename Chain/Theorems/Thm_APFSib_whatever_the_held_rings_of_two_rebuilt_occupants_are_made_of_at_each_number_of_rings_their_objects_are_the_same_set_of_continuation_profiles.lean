/-
name: APFSib_whatever_the_held_rings_of_two_rebuilt_occupants_are_made_of_at_each_number_of_rings_their_objects_are_the_same_set_of_continuation_profiles
title: Whatever the held rings of two rebuilt occupants are made of, at each number of rings their objects are the same set of continuation profiles
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. each_state_has_its_like: every state of the one has a state of the other with the same outputs, records and future.
 2. there_is_only_one: so the objects of the one are the objects of the other.
note:  It is a short step from the row that says what can follow is read off the outputs. It is of occupants built as the rebuilt one is. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings

set_option autoImplicit false

namespace APFSib.OnlyOne

open APFBuilder.OccupantRebuilt APFBuilder.K1OnHeldRings

variable (m m' : Made) (eps : NNReal) (C : ℕ → NNReal)

/-- **1.** Every state of the one has a state of the other with the same outputs, the same records and the same future. -/
theorem each_state_has_its_like (g : ℕ) (x : StM m g) :
    ∃ y : StM m' g, seen m' y = seen m x ∧ CtM m' eps C g y = CtM m eps C g x := by
  obtain ⟨z, hz⟩ := m'.every g (m.outs g x.1)
  have s : seen m' ((z, x.2) : StM m' g) = seen m x := Prod.ext hz rfl
  exact ⟨(z, x.2), s, by
    rw [what_can_follow_is_read_off_the_outputs, what_can_follow_is_read_off_the_outputs, s]⟩

/-- **2. There is only one occupant.** With the same number of rings, whatever they are made of, the objects are the same. -/
theorem there_is_only_one (g : ℕ) : Set.range (CtM m eps C g) = Set.range (CtM m' eps C g) := by
  ext P
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, _, e⟩ := each_state_has_its_like m m' eps C g x
    exact ⟨y, e⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, _, e⟩ := each_state_has_its_like m' m eps C g x
    exact ⟨y, e⟩

end APFSib.OnlyOne
