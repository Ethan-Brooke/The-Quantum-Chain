/-
name: APFSib_every_finite_protocol_on_finitely_many_contexts_of_the_rebuilt_occupant_has_shares_of_whole_bills_that_are_those_of_density_matrices_and_positive_contractions
title: Every finite protocol on finitely many contexts of the rebuilt occupant has shares of whole bills that are those of density matrices and positive contractions
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 every_finite_protocol_on_its_contexts_is_sound: contexts of any numbers of rings, and any states, questions and measurements there.
note:  Items (i) to (iv) only, with the share of whole bills in item (iv), as in record 259, and not a chance. That the draws needed can run from where the occupant sits is still a condition (Auditor 280). Nothing is said of
 two occupants at one place. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_states_and_events_of_two_members_of_one_context_have_the_tensor_products_of_their_matrices_and_the_frame_between_them_is_unitary
import Theorems.Thm_APFSib_matrices_in_blocks_add_their_traces_multiply_block_by_block_and_are_positive_where_each_block_is
import Theorems.Thm_APFSib_finitely_many_sound_fragments_of_any_sizes_are_together_one_sound_fragment_and_so_is_every_part_of_it
import Definitions.Def_APFSib_AQuestionOfEachOfTwoMembersAskedTogetherAndTheTwoMembersAsACompositeOfTheirFragments
import Definitions.Def_APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings
import Definitions.Def_APFSib_FinitelyManyFragmentsAsOneAndTheirMatricesInBlocks
import Definitions.Def_APFSib_TheMatricesInBlocksThatMakeFinitelyManySoundFragmentsOne

set_option autoImplicit false

namespace APFSib.EveryProtocol

open APFSib.ClosingOnTheOccupant APFSib.PartOfAFragment APFSib.ManyContexts

/-- **Take finitely many contexts of the rebuilt occupant, of any numbers of rings. Whatever states, questions and
measurements a protocol uses there, its table of shares is that of density matrices and positive contractions.** -/
theorem every_finite_protocol_on_its_contexts_is_sound {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (eps : ℝ) (heps : 0 < eps)
    (T : ∀ g : ℕ, APFSib.MobiusOccupant.ContextHoldReach.Outs g → List (APFSib.HeldRingWorld.Hold g))
    (hT : ∀ g o, APFSib.K1Experiments.Tests (T g o) o) {P : APFTarget.Fragment}
    (i : PartOf P (joined fun k => fragment (n := n k) eps heps (T (n k)) (hT (n k)))) : APFTarget.SoundTarget P :=
  any_part_of_finitely_many (fun k => ⟨sound eps heps (T (n k)) (hT (n k))⟩) i

end APFSib.EveryProtocol
