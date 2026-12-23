/-
name: APFSib_WhatAFamilyLeavesOverHowLargeAMatrixIsAndByHowMuchADiagonalRules
title: What a family leaves over, how large a matrix is, and by how much a diagonal rules
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 over: the unit less the summed squares. bulk: the sizes of the entries, added. rules: a diagonal entry less the rest of its row.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Mathlib.Topology.Instances.Matrix
import Definitions.Def_APFSib_TheSummedSquaresOfAnEventsBranchesAndWhatIsSuchASum
import Theorems.Thm_APFSib_a_self_adjoint_whole_number_matrix_ruled_by_its_diagonal_is_a_sum_of_squares_of_merged_runs

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n r : ℕ}

/-- What a family of matrices leaves over from the unit. -/
noncomputable def over (B : Fin r → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 - ∑ i, (B i)ᴴ * B i

/-- The sizes of a matrix's entries, summed. -/
noncomputable def bulk (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖A a b‖

/-- How far the diagonal rules the row of ring `i`. -/
noncomputable def rules (i : Fin n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := (A i i).re - ∑ j ∈ Finset.univ.erase i, (|(A i j).re| + |(A i j).im|)

end APFSib.ClosingOnTheOccupant
