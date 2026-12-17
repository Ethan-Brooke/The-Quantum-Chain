/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheOccupantsRunsAsTheProcessesOfItsFragmentOnNRingsAndTheDensityOfANumber
title: The occupant's runs as the processes of its fragment on n rings, and the density of a number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 19:48 Pacific: "y", to this seat's question of 19:47: "Should I start on
 item (vi)?" Item (vi) of the far end as typed (28 November): each deterministic process acts through a Kraus
 family summing to one. The occupant's fragment on n rings (Sib 550). The runs of ring knocks and ring
 exchanges on n rings and their matrices (the master's RMove and ract); a run's matrix is unitary (clause 7's
 end on n rings, `ract_unitary`).
status: SUPPLIED definitions. The typing choice: the fragment's processes are the occupant's runs, each acting on
 a number of size one by its matrix. A run keeps the size, by the unitarity on file, so it carries a state to a
 state.
statement: in words. occupantProcesses n: the processes of the occupant's fragment on n rings, one for each run,
 a run acting on a state's number by the run's matrix. densityOf x: the matrix whose entry at a and b is x a
 times the conjugate of x b.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOccupantsFragmentOnNRingsItsStatesNumbersOfSizeOneItsEffectsTheReadoutAlgebrasMembersEveryStateReadsBetweenNoughtAndItsSizeAndItsWeightTheStatesReading
import Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate

set_option autoImplicit false

namespace APFSib.TheFarEndAtTheEnds

open APFTarget APFSib.K2Readout APFOccupant.RingWordsSpread Matrix

variable {n : ℕ}

/-- The processes of the occupant's fragment on `n` rings: the runs, each acting on a state's number by its
matrix. The size is kept because a run's matrix is unitary. -/
noncomputable def occupantProcesses (n : ℕ) : Processes (occupantFragment n) where
  Pr := List (RMove n)
  act w s := ⟨ract w *ᵥ s.1, by
    have h := twoEnded_context s.1 s.1 (ract w)ᴴ 1 (ract w)
    rw [Matrix.mul_one, ract_unitary, conjTranspose_conjTranspose] at h
    exact h.symm.trans s.2⟩

/-- The density of a number: the entry at `a` and `b` is `x a` times the conjugate of `x b`. -/
def densityOf (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun a b => x a * star (x b)

end APFSib.TheFarEndAtTheEnds
