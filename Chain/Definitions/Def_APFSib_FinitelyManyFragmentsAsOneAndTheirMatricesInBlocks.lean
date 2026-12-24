/-
name: APFSib_FinitelyManyFragmentsAsOneAndTheirMatricesInBlocks
title: Finitely many fragments as one, and their matrices in blocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 joined: a state is a state of one of them; an effect asks one of each, or nothing there; a measurement is one for each. Idx, blocks: the matrices in blocks. asked: the matrix of what is asked in one.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Definitions.Def_APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole
import Theorems.Thm_APFSib_a_part_of_a_sound_fragment_is_sound_and_so_are_its_processes_and_its_composites_on_the_same_matrices

set_option autoImplicit false

namespace APFSib.ManyContexts

open APFTarget Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Finitely many fragments as one: a state is a state of one of them; an effect asks one of each, or nothing there;
a measurement is one for each, and its outcomes are theirs. -/
noncomputable def joined (F : ι → Fragment) : Fragment where
  St := Σ i, (F i).St
  Ef := ∀ i, Option (F i).Ef
  Ms := ∀ i, (F i).Ms
  Out := fun m => Σ i, (F i).Out (m i)
  outFin := fun m => by letI := fun i => (F i).outFin (m i); infer_instance
  effectOf := fun m o => Function.update (fun _ => none) o.1 (some ((F o.1).effectOf (m o.1) o.2))
  weight := fun s x => (x s.1).elim 0 fun y => (F s.1).weight s.2 y

variable {F : ι → Fragment} (R : ∀ i, SoundRep (F i))

abbrev Idx := Σ i, Fin (R i).n

/-- A matrix for each fragment, as one matrix in blocks. -/
noncomputable def blocks (D : ∀ i, Matrix (Fin (R i).n) (Fin (R i).n) ℂ) :
    Matrix (Fin (Fintype.card (Idx R))) (Fin (Fintype.card (Idx R))) ℂ :=
  (blockDiagonal' D).submatrix (Fintype.equivFin (Idx R)).symm (Fintype.equivFin (Idx R)).symm

/-- The matrix of what is asked in one fragment: its effect's, or nought. -/
noncomputable def asked (i : ι) (x : Option (F i).Ef) : Matrix (Fin (R i).n) (Fin (R i).n) ℂ := x.elim 0 (R i).e

end APFSib.ManyContexts
