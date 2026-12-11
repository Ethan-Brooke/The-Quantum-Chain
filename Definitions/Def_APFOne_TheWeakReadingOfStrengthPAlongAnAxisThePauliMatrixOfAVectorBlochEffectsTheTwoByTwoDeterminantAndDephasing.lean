/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 300, 2026-11-29; not gated, not reviewed)
name: APFOne_TheWeakReadingOfStrengthPAlongAnAxisThePauliMatrixOfAVectorBlochEffectsTheTwoByTwoDeterminantAndDephasing
title: The weak reading of strength p along an axis, the Pauli matrix of a vector, Bloch effects, the two-by-two
 determinant, and dephasing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task". This seat's NOTE of 19:26 (M3, the core, proved on paper), sections 2 and 3, and its NOTE of 19:04
 (the exact split). Sib's coordination NOTE (15:55), piece M3. Sib's steering Def (M2, the two-by-two matrices).
status: SUPPLIED definitions: standard two-by-two matrix algebra, named. Nothing is derived from the inputs.
statement: in words.
 1. pauli v: the matrix v 0 times the first Pauli matrix plus v 1 times the second plus v 2 times the third.
 2. halfProj a: one half of one plus pauli a, the projection onto the side along a when a is a unit vector.
 3. weakPlus p a: the square root of p times halfProj a plus the square root of 1 - p times halfProj of -a, the
    weak reading's map of strength p along a; weakPlus p (-a) is the other outcome's map.
 4. blochEff α r: α times one plus pauli r, a rank-one effect when r is a unit vector and α is not negative.
 5. det2 A: the determinant of a two-by-two matrix.
 6. dephase G: the diagonal of G, kept on the diagonal, nought off it.
note: The world's weak gadget (row 159) has p one third, each branch half a weak map after a turn about the third
 axis. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open APFSib.Steering
open scoped Matrix

namespace APFOne.WeakSplit

/-- 1. The Pauli matrix of a vector. -/
def pauli (v : Fin 3 → ℝ) : M2 :=
  !![(v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I; (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, -(v 2 : ℂ)]

/-- 2. One half of one plus the Pauli matrix: a projection for a unit vector. -/
noncomputable def halfProj (a : Fin 3 → ℝ) : M2 := (1 / 2 : ℂ) • (1 + pauli a)

/-- 3. The weak reading's map of strength p along a. -/
noncomputable def weakPlus (p : ℝ) (a : Fin 3 → ℝ) : M2 :=
  (Real.sqrt p : ℂ) • halfProj a + (Real.sqrt (1 - p) : ℂ) • halfProj (-a)

/-- 4. A Bloch effect. -/
noncomputable def blochEff (α : ℝ) (r : Fin 3 → ℝ) : M2 := (α : ℂ) • (1 + pauli r)


/-- 5. The determinant of a two-by-two matrix. -/
def det2 (A : M2) : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- 6. Dephasing: the diagonal, nought off it. -/
def dephase (G : M2) : M2 := !![G 0 0, 0; 0, G 1 1]

end APFOne.WeakSplit
