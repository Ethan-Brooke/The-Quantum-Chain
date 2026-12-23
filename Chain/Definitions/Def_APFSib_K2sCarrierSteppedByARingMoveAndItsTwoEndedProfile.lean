/-
name: APFSib_K2sCarrierSteppedByARingMoveAndItsTwoEndedProfile
title: K2's carrier stepped by a ring move, and its two-ended profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. kstep: a number on n rings, moved by a ring move's matrix. inEnd: its scores with the number at the in-end.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Mathlib.Data.Matrix.Basis
import Definitions.Def_APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters
import Theorems.Thm_APFSib_on_one_raw_block_the_minimal_predictor_of_a_joint_in_one_sense_has_the_products_as_its_states_and_does_not_see_the_hand

set_option autoImplicit false

namespace APFSib.K2CarrierPredictor

open APFSib.Predictor APFSib.PredictorAt21Dec APFSib.K2Readout APFOccupant.RingWordsSpread

open Matrix Complex

variable {n : ℕ}

/-- K2's carrier stepped by a ring move: the move's matrix applied to the number. -/
noncomputable def kstep (m : RMove n) (x : Fin n → ℂ) : Fin n → ℂ := rmat m *ᵥ x

/-- The two-ended profile with the carrier at the in-end. -/
noncomputable def inEnd (x : Fin n → ℂ) : (Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ → ℝ :=
  fun p => twoEnded x p.1 p.2

end APFSib.K2CarrierPredictor
