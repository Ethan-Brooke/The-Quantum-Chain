/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 301, 2026-11-29; not gated, not reviewed)
name: APFOne_TheScalarTupleOfAListOfNumbersAVectorReadAlongVWithAGivenChanceTheReadingsTwoHalvesAsOneUnitaryAndTheInverseOfTheWeakMap
title: The scalar tuple of a list of numbers, a vector read along v with a given chance, the reading's two halves as
 one unitary, and the inverse of the weak map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". Sib's M1 Def, the tuple laws (draft b9594b98, her MSG_252 of 19:25), carried here byte for byte. This
 seat's MSG_254 (20:03), items 1 to 5, and its NOTE of 19:58, section 3. Rows 161 and 162.
status: SUPPLIED definitions: named matrices and tuples. Nothing is derived from the inputs.
statement: in words.
 1. scal c: the tuple whose outcome o is c o times one.
 2. zv v t: the vector (v (√t − √(1 − t))/√2, (√t + √(1 − t))/√2). For a unit number v and t in [0, 1] it is a unit
    vector, and Py v reads it with chance t.
 3. ymatR r v: the matrix with columns (r v, r) and (−r v, r). With r · r = 1/2 it is a unitary whose columns are the
    two halves of the reading Py v.
 4. weakInv p a: (√p)⁻¹ halfProj a + (√(1 − p))⁻¹ halfProj (−a), the inverse of weakPlus p a when 0 < p < 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTupleLawsFamiliesOfSetsOfKOutcomeTuplesTheLeafTurnReadingAndQuarterLawsOutcomeByOutcomeAWeakLawOfAStrengthAndTheApproachedTuples
import Definitions.Def_APFOne_TheWeakReadingOfStrengthPAlongAnAxisThePauliMatrixOfAVectorBlochEffectsTheTwoByTwoDeterminantAndDephasing

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFOne.Core

/-- 1. The scalar tuple of a list of numbers. -/
abbrev scal {k : ℕ} (c : Fin k → ℝ) : Fin k → M2 := fun o => ((c o : ℝ) : ℂ) • (1 : M2)

/-- 2. A vector read along `v` with chance `t`. -/
noncomputable abbrev zv (v : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ![v * (((Real.sqrt t - Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ),
    (((Real.sqrt t + Real.sqrt (1 - t)) / Real.sqrt 2 : ℝ) : ℂ)]

/-- 3. The two halves of the reading along `v`, as the columns of one unitary. -/
abbrev ymatR (r v : ℂ) : M2 := !![r * v, -(r * v); r, r]

/-- 4. The inverse of the weak map, for a strength strictly between nought and one. -/
noncomputable abbrev weakInv (p : ℝ) (a : Fin 3 → ℝ) : M2 :=
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • WeakSplit.halfProj a + (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) • WeakSplit.halfProj (-a)

end APFOne.Core
