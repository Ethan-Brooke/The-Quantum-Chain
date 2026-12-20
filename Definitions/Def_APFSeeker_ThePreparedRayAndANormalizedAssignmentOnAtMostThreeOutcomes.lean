/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_ThePreparedRayAndANormalizedAssignmentOnAtMostThreeOutcomes
title: Candidate weights on the actual measurement type and the direction of the prepared number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: Candidate weights on the actual measurement type and the direction of the prepared number. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_far_end_at_the_ends_of_record_the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form_by_clause_11_and_trace_duality_and_its_effects_and_measurements_are_saturated
import Definitions.Def_APFSib_TheOccupantsFragmentOnNRingsItsStatesNumbersOfSizeOneItsEffectsTheReadoutAlgebrasMembersEveryStateReadsBetweenNoughtAndItsSizeAndItsWeightTheStatesReading

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

abbrev Mx (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def valid (A : Mx n) : Prop := A.PosSemidef ∧ (1 - A).PosSemidef

/-- One value per effect across all uses. Values away from the effect interval are unused. -/
def small (W : Mx n → ℝ) : Prop :=
  ∀ m : OccMs n, m.1 ≤ 3 →
    (∀ i, 0 ≤ W (m.2.1 i).1) ∧ ∑ i, W (m.2.1 i).1 = 1

noncomputable def ray (x : OccSt n) : Mx n := vecMulVec x.1 (star x.1)

end Seeker.Odds313
