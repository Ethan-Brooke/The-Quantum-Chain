/-
APF Foundation Ledger — private research, Sib
name: APFSib_PhaseAndCoordinateOutcomesOnTheJointTheBlockedReferencesAndTheSupportPremisesThatFixTheJointTests
title: Phase and coordinate outcomes on the joint, the blocked references, and the support premises that fix the joint tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:53): "Yes, inform the team then derive your missing part". Auditor 230 by Builder
 549: native preparations have equal radii, so readings on native pairs cannot fix a joint test containing Z;
 wanted, an unequal-radius preparation or another physical constraint on the joint test. Seeker 312 (coordinate
 selections; the phase test), Seeker 315 (two blocked controls fix a binary effect), this seat's native-tests packet
 (Closet 4e50153).
status: definitions only.
statement: Supplied definitions.
 1. uOut a: the direction of the phase test's outcome a (0 passes, 1 fails): (1, -i) and (1, i). Pout a: the
    phase test's outcome a as an effect, the phase test and its complement.
 2. Qsel b: the coordinate selection of ring b, diag(1, 0) and diag(0, 1).
 3. knocked: flat knocked once on ring 1, (c, ic). blocked a: the native reference where the phase outcome a cannot
    pass: (c, ic) for the pass, (c, -ic) (three knocks) for the fail.
 4. other a: the other outcome.
 5. PhaseThenCoordinate E: four joint outcomes E a b (the first member's phase outcome a, the second member's ring b)
    that are positive; whose sum over a is the corner selection of the second member's ring b; and that read nought
    on the pairs of the first member's blocked reference with flat and with knocked.
 6. CoordinateThenPhase F: the same with the members' roles exchanged.
 7. yzOf E and zyOf F: the signed sums, Y with Z and Z with Y.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Definitions.Def_APFSib_TheCoordinateTestThePhaseTestAMembersReadingOfYAndTheCrossedAndStraightSums

set_option autoImplicit false

namespace APFSib.NativeJointTests

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.NativeTests
open scoped Kronecker ComplexOrder

/-- 1. The directions of the phase test's outcomes: 0 passes, 1 fails. -/
def uOut : Fin 2 → Fin 2 → ℂ := ![![1, -I], ![1, I]]

/-- 1. The phase test's outcomes as effects. -/
noncomputable def Pout : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Pph, 1 - Pph]

/-- 2. The coordinate selection of ring 1. -/
def Q1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- 2. The coordinate selections. -/
def Qsel : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Q0, Q1]

/-- 3. Flat knocked once on ring 1. -/
noncomputable def knocked : Fin 2 → ℂ := ![c, I * c]

/-- 3. The native reference where the phase outcome cannot pass. -/
noncomputable def blocked : Fin 2 → Fin 2 → ℂ := ![![c, I * c], ![c, -I * c]]

/-- 4. The other outcome. -/
def other : Fin 2 → Fin 2 := ![1, 0]

/-- 5. Four joint outcomes: the first member's phase outcome, then the second member's ring. -/
def PhaseThenCoordinate (E : Fin 2 → Fin 2 → Matrix J J ℂ) : Prop :=
  (∀ a b, (E a b).PosSemidef) ∧
  (∀ b, E 0 b + E 1 b = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b) ∧
  (∀ a b, jread (pair (blocked a) flat) (E a b) = 0 ∧ jread (pair (blocked a) knocked) (E a b) = 0)

/-- 6. Four joint outcomes: the first member's ring, then the second member's phase outcome. -/
def CoordinateThenPhase (F : Fin 2 → Fin 2 → Matrix J J ℂ) : Prop :=
  (∀ a b, (F a b).PosSemidef) ∧
  (∀ a, F a 0 + F a 1 = Qsel a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
  (∀ a b, jread (pair flat (blocked b)) (F a b) = 0 ∧ jread (pair knocked (blocked b)) (F a b) = 0)

/-- 7. The signs of Y on the phase outcomes and of Z on the rings. -/
def sgnY : Fin 2 → ℂ := ![-1, 1]

/-- 7. The signs of Z on the rings. -/
def sgnZ : Fin 2 → ℂ := ![1, -1]

/-- 7. Y with Z, from four joint outcomes. -/
noncomputable def yzOf (E : Fin 2 → Fin 2 → Matrix J J ℂ) : Matrix J J ℂ :=
  ∑ a, ∑ b, (sgnY a * sgnZ b) • E a b

/-- 7. Z with Y, from four joint outcomes. -/
noncomputable def zyOf (F : Fin 2 → Fin 2 → Matrix J J ℂ) : Matrix J J ℂ :=
  ∑ a, ∑ b, (sgnZ a * sgnY b) • F a b

end APFSib.NativeJointTests
