/-
name: APFSib_finitely_many_sound_fragments_of_any_sizes_are_together_one_sound_fragment_and_so_is_every_part_of_it
title: Finitely many sound fragments of any sizes are together one sound fragment, and so is every part of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 finitely_many_sound_fragments_are_one, any_part_of_finitely_many: with `soundJoined`, the matrices in blocks.
note:  "Joined" is Sib's typing: a state sits in one of the contexts, and an effect asks one question in each, or none there. Shares and not chances, as in record 259. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMatricesInBlocksThatMakeFinitelyManySoundFragmentsOne
import Theorems.Thm_APFSib_matrices_in_blocks_add_their_traces_multiply_block_by_block_and_are_positive_where_each_block_is
import Theorems.Thm_APFSib_a_part_of_a_sound_fragment_is_sound_and_so_are_its_processes_and_its_composites_on_the_same_matrices
import Definitions.Def_APFSib_FinitelyManyFragmentsAsOneAndTheirMatricesInBlocks
import Definitions.Def_APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole

set_option autoImplicit false

namespace APFSib.ManyContexts

open APFTarget Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {F : ι → Fragment} (R : ∀ i, SoundRep (F i))

theorem finitely_many_sound_fragments_are_one (h : ∀ i, SoundTarget (F i)) : SoundTarget (joined F) :=
  ⟨soundJoined fun i => (h i).some⟩

/-- **So any protocol on finitely many sound contexts, of any sizes, is sound:** a part of the joined fragment. -/
theorem any_part_of_finitely_many (h : ∀ i, SoundTarget (F i)) {P : Fragment}
    (i : APFSib.PartOfAFragment.PartOf P (joined F)) : SoundTarget P :=
  APFSib.PartOfAFragment.a_part_of_a_sound_fragment_is_sound i (finitely_many_sound_fragments_are_one h)

end APFSib.ManyContexts
