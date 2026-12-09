/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 303, 2026-11-29; not gated, not reviewed)
name: APFOne_TheTrinesVectorsAndEffectsItsScoreOfAThreeOutcomeTupleAndTheFamilyOfPOVMsWhoseScoreAfterEveryTurnIsAtMostOnePlusHalfRootThree
title: The trine's vectors and effects, its score of a three-outcome tuple, and the family of POVMs whose score after
 every turn is at most one plus half of the root of three
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task"; 21:10: "Proceed". Sib's MSG_261 (21:09): the split, M4 hers, the form without closure, M5 and M6 this
 seat's. This seat's MSG_262 (21:17). Sib's M1 and M2 (rows 165 and 166), and row 167.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. trineVec: the vectors (1, 0), (1/2, √3/2) and (1/2, −√3/2).
 2. trineScore E: Σₒ the real part of ⟨trineVec o | E o | trineVec o⟩, for a three-outcome tuple E.
 3. simFam: at the one situation, the three-outcome tuples whose outcomes are PCf and sum to one, and whose score,
    after turning the tuple by any unitary V, is at most 1 + √3/2.
 4. trine o: two thirds of the projection onto trineVec o.
note: The trine scores 2. Every post-processed reading in one basis scores at most 1 + √3/2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTupleLawsFamiliesOfSetsOfKOutcomeTuplesTheLeafTurnReadingAndQuarterLawsOutcomeByOutcomeAWeakLawOfAStrengthAndTheApproachedTuples
import Definitions.Def_APFOne_TheWeakReadingOfStrengthPAlongAnAxisThePauliMatrixOfAVectorBlochEffectsTheTwoByTwoDeterminantAndDephasing

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.NoGo

/-- 1. The trine's vectors. -/
noncomputable def trineVec : Fin 3 → Fin 2 → ℂ :=
  ![![1, 0], ![1 / 2, ((Real.sqrt 3 / 2 : ℝ) : ℂ)], ![1 / 2, -((Real.sqrt 3 / 2 : ℝ) : ℂ)]]

/-- 2. The trine's score of a three-outcome tuple. -/
noncomputable def trineScore (E : Fin 3 → M2) : ℝ := ∑ o, (form (E o) (trineVec o)).re

/-- 3. The family: POVMs whose score after every turn is at most 1 + √3/2. -/
def simFam : Unit → Set (Fin 3 → M2) := fun _ => {E | (∀ o, PCf (E o)) ∧ ∑ o, E o = 1 ∧
  ∀ V : M2, Vᴴ * V = 1 → trineScore (fun o => Vᴴ * E o * V) ≤ 1 + Real.sqrt 3 / 2}

/-- 4. The trine: two thirds of each of the three projections. -/
noncomputable def trine : Fin 3 → M2 :=
  fun o => ((2 / 3 : ℝ) : ℂ) • Matrix.of (fun i j => trineVec o i * star (trineVec o j))

end APFOne.NoGo
