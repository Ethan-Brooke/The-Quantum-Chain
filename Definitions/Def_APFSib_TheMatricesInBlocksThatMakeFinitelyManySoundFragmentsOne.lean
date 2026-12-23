/-
name: APFSib_TheMatricesInBlocksThatMakeFinitelyManySoundFragmentsOne
title: The matrices in blocks that make finitely many sound fragments one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 soundJoined: density matrices, positive contractions and the trace rule, in blocks.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Definitions.Def_APFSib_FinitelyManyFragmentsAsOneAndTheirMatricesInBlocks
import Definitions.Def_APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole
import Theorems.Thm_APFSib_matrices_in_blocks_add_their_traces_multiply_block_by_block_and_are_positive_where_each_block_is
import Theorems.Thm_APFSib_a_part_of_a_sound_fragment_is_sound_and_so_are_its_processes_and_its_composites_on_the_same_matrices

set_option autoImplicit false

namespace APFSib.ManyContexts

open APFTarget Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {F : ι → Fragment} (R : ∀ i, SoundRep (F i))

/-- **Finitely many sound fragments, of any sizes, are one sound fragment.** -/
noncomputable def soundJoined : SoundRep (joined F) where
  n := Fintype.card (Idx R)
  ρ := fun s => blocks R (Pi.single s.1 ((R s.1).ρ s.2))
  e := fun x => blocks R fun i => asked R i (x i)
  effects_pos := fun x => by
    refine ⟨pos_blocks R _ fun i => ?_, ?_⟩
    · cases h : x i with
      | none => simpa [asked, h] using pos_zero
      | some y => simpa [asked, h] using ((R i).effects_pos y).1
    · rw [← one_blocks R, sub_blocks]
      refine pos_blocks R _ fun i => ?_
      cases h : x i with
      | none => simpa [asked, h] using pos_one
      | some y => simpa [asked, h] using ((R i).effects_pos y).2
  states_density := fun s => by
    obtain ⟨i, s⟩ := s
    refine ⟨pos_blocks R _ fun j => ?_, ?_⟩
    · by_cases e : j = i
      · subst e; rw [Pi.single_eq_same]; exact ((R j).states_density s).1
      · rw [Pi.single_eq_of_ne e]; exact pos_zero
    · rw [tr_blocks, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; exact ((R i).states_density s).2
      · intro j _ e; rw [Pi.single_eq_of_ne e]; simp [tr]
      · intro e; exact absurd (Finset.mem_univ i) e
  meas_sum := fun m => by
    let := fun i => (F i).outFin (m i)
    rw [← one_blocks R]
    ext a b
    obtain ⟨⟨i, a⟩, rfl⟩ := (Fintype.equivFin (Idx R)).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := (Fintype.equivFin (Idx R)).surjective b
    rw [Matrix.sum_apply]
    simp only [blocks, submatrix_apply, Equiv.symm_apply_apply]
    by_cases e : i = j
    · subst e
      simp only [blockDiagonal'_apply_eq]
      rw [← (R i).meas_sum (m i), Matrix.sum_apply]
      change (∑ o : Σ k, (F k).Out (m k), _) = _
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun o _ => by simp [joined, asked]
      · intro k _ ne
        exact Finset.sum_eq_zero fun o _ => by simp [joined, asked, Function.update_of_ne (Ne.symm ne)]
      · intro e; exact absurd (Finset.mem_univ i) e
    · simp only [blockDiagonal'_apply_ne _ _ _ e, Finset.sum_const_zero]
  weight_trace := fun s x => by
    obtain ⟨i, s⟩ := s
    rw [mul_blocks, tr_blocks, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      cases h : x i with
      | none => simp [joined, asked, h, tr]
      | some y => simpa [joined, asked, h] using (R i).weight_trace s y
    · intro j _ e; rw [Pi.single_eq_of_ne e, zero_mul]; simp [tr]
    · intro e; exact absurd (Finset.mem_univ i) e

end APFSib.ManyContexts
