/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 759; research, record 196)
name: APFOne_AWaysWeightItsRankOneMatrixAndRayReadAsFourComplexEntriesAndAFieldsTotalWeightOverAllPlaces
title: A way's weight, its rank-one matrix and ray read as four complex entries, and a field's total weight over all
 places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:55 Pacific: "Derive the final two readings". The two readings left
 in pass 758 (rows 1649 to 1651): that the grid's spacing and a round are physical lengths and times, and that
 dividing out the eighth turn is physically idle. Record 218: at K5 a way's number is carried as its rank-one
 matrix, its ray and its weight, any phase of modulus one forgotten.
status: DEFINITIONS; research rows under record 196.
statement: (1) wt: a way's weight on its two complex parts, the sum of their squared moduli. (2) rankOne: its rank-one
 matrix, read as four complex entries, each part times the conjugate of each. (3) rayOf: its ray, the rank-one
 matrix over the weight. (4) fieldWeight: a field's total weight, summed over all places, in the extended
 non-negative reals so that every field has one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a trace, a weight or a
 share is a probability.
-/
import Definitions.Def_APFOne_TheRoundAsAQuaternionItsActionOnAWaysPartsTheWeylEvolutionAndHamiltonianThePauliMapsAndTheHadamardFrame
set_option autoImplicit false

open APFOne.WeylStep APFPaper6.TurnRule3
open scoped ENNReal

namespace APFOne.WeylLimit

/-- 1. A way's weight on its two complex parts: the sum of their squared moduli. -/
def wt (w : C2) : ℝ := Complex.normSq w.1 + Complex.normSq w.2

/-- 2. A way's rank-one matrix, read as four complex entries: each part times the conjugate of each. -/
def rankOne (w : C2) : ℂ × ℂ × ℂ × ℂ :=
  (w.1 * (starRingEnd ℂ) w.1, w.1 * (starRingEnd ℂ) w.2, w.2 * (starRingEnd ℂ) w.1, w.2 * (starRingEnd ℂ) w.2)

/-- 3. A way's ray: its rank-one matrix over its weight. -/
noncomputable def rayOf (w : C2) : ℂ × ℂ × ℂ × ℂ :=
  (((wt w : ℂ))⁻¹ * (rankOne w).1, ((wt w : ℂ))⁻¹ * (rankOne w).2.1, ((wt w : ℂ))⁻¹ * (rankOne w).2.2.1,
    ((wt w : ℂ))⁻¹ * (rankOne w).2.2.2)

/-- 4. A field's total weight, summed over all places, in the extended non-negative reals. -/
noncomputable def fieldWeight (ψ : V3 → C2) : ℝ≥0∞ := ∑' p, ENNReal.ofReal (wt (ψ p))

end APFOne.WeylLimit
