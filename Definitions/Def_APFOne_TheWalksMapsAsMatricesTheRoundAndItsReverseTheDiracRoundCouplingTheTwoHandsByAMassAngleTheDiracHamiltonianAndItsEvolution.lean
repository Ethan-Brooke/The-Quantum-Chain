/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 760; research, record 196)
name: APFOne_TheWalksMapsAsMatricesTheRoundAndItsReverseTheDiracRoundCouplingTheTwoHandsByAMassAngleTheDiracHamiltonianAndItsEvolution
title: The walk's maps as matrices, the round and its reverse, the Dirac round coupling the two hands by a mass
 angle, the Dirac Hamiltonian and its evolution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:00 Pacific: "Here it comes. Proceed", after this seat's reply of
 16:03 named mass as the next target: coupling the two hands into a Dirac walk. Used: pass 757's symbol (rows 1647
 and 1648); pass 758's Weyl limit (rows 1649 to 1651).
status: DEFINITIONS; research rows under record 196.
statement: (1) M2 and M4: complex matrices on a way's two parts, and on two ways' four. (2) gX, gY, gZ: the walk's
 three maps as matrices. (3) stepM: a one-axis step, cos t less i sin t times a map. (4) kC: a real momentum times a
 complex number. (5) roundM: the round, the first axis's step after the third's after the second's. (6) roundBackM:
 the round reversed, each step undone in the opposite order. (7) diracRound: the round on one hand and its reverse
 on the other, each times cos of a mass angle, the hands coupled by i sin of it. (8) kDotG: the momentum on the
 three maps. (9) alphaM: a map on one hand and its negative on the other; betaM: minus the exchange of the hands.
 (10) diracH: the momentum on the three maps on one hand, its negative on the other, coupled by minus the mass.
 (11) diracEvol: the exponential of t times minus i times the Dirac Hamiltonian. (12) toVec: a way's two parts as
 a vector.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheRoundOnComplexFieldsAPlaneWaveItsSymbolAOneAxisStepInAMapsFrameAndAWaysNumberReadAsTwoComplexNumbers
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
set_option autoImplicit false

open APFOne.WeylStep

namespace APFOne.DiracWalk

/-- 1. Complex matrices on a way's two parts. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ
/-- 1. Complex matrices on two ways' four parts, the first hand's two then the second's. -/
abbrev M4 : Type := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- 2. The walk's first map, `cGx`, as a matrix. -/
def gX : M2 := !![1, 0; 0, -1]
/-- 2. The walk's second map, `cGy`, as a matrix. -/
def gY : M2 := !![0, Complex.I; -Complex.I, 0]
/-- 2. The walk's third map, `cGz`, as a matrix. -/
def gZ : M2 := !![0, 1; 1, 0]

/-- 3. A one-axis step: cos t times one, less i sin t times a map. -/
noncomputable def stepM (t : ℂ) (g : M2) : M2 := Complex.cos t • (1 : M2) - (Complex.I * Complex.sin t) • g

/-- 4. A real momentum times a complex number. -/
def kC (s : ℂ) (k : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ := (s * k.1, s * k.2.1, s * k.2.2)

/-- 5. The round: the step along the first axis after the step along the third after the step along the second. -/
noncomputable def roundM (κ : ℂ × ℂ × ℂ) : M2 := stepM κ.1 gX * stepM κ.2.2 gZ * stepM κ.2.1 gY

/-- 6. The round reversed: each step undone, in the opposite order. -/
noncomputable def roundBackM (κ : ℂ × ℂ × ℂ) : M2 := stepM (-κ.2.1) gY * stepM (-κ.2.2) gZ * stepM (-κ.1) gX

/-- 7. The Dirac round at mass μ and momentum k, scaled by s: the round on the first hand and its reverse on the
second, each times cos of the mass angle s μ, the hands coupled by i sin of it. -/
noncomputable def diracRound (μ : ℝ) (k : ℝ × ℝ × ℝ) (s : ℂ) : M4 :=
  Matrix.fromBlocks (Complex.cos (s * μ) • roundM (kC s k)) ((Complex.I * Complex.sin (s * μ)) • (1 : M2))
    ((Complex.I * Complex.sin (s * μ)) • (1 : M2)) (Complex.cos (s * μ) • roundBackM (kC s k))

/-- 8. The momentum on the three maps. -/
def kDotG (k : ℝ × ℝ × ℝ) : M2 := (k.1 : ℂ) • gX + (k.2.1 : ℂ) • gY + (k.2.2 : ℂ) • gZ

/-- 9. A map on the first hand and its negative on the second. -/
def alphaM (g : M2) : M4 := Matrix.fromBlocks g 0 0 (-g)
/-- 9. Minus the exchange of the hands. -/
def betaM : M4 := Matrix.fromBlocks 0 (-1) (-1) 0

/-- 10. The Dirac Hamiltonian at mass μ and momentum k: the momentum on the three maps on the first hand, its
negative on the second, the hands coupled by minus the mass. -/
def diracH (μ : ℝ) (k : ℝ × ℝ × ℝ) : M4 :=
  Matrix.fromBlocks (kDotG k) (-(μ : ℂ) • (1 : M2)) (-(μ : ℂ) • (1 : M2)) (-kDotG k)

/-- 11. The Dirac evolution through time t: the exponential of t times minus i times the Dirac Hamiltonian. -/
noncomputable def diracEvol (μ : ℝ) (k : ℝ × ℝ × ℝ) (t : ℝ) : M4 :=
  NormedSpace.exp ((t : ℂ) • (-Complex.I • diracH μ k))

/-- 12. A way's two parts as a vector. -/
def toVec (v : C2) : Fin 2 → ℂ := ![v.1, v.2]

end APFOne.DiracWalk
