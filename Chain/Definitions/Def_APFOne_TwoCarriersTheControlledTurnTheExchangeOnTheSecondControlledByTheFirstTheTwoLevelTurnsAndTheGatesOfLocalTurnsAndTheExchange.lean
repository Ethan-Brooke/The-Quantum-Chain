/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 307, 2026-11-30; not gated, not reviewed)
name: APFOne_TwoCarriersTheControlledTurnTheExchangeOnTheSecondControlledByTheFirstTheTwoLevelTurnsAndTheGatesOfLocalTurnsAndTheExchange
title: Two carriers: the controlled turn, CNOT, the two-level turns, and the gates, local turns and CNOT
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 08:09 Pacific: "Go", to this seat's plan of 08:06 (MSG_278), piece
 U1: universality on rank four, exact, for pure matrices. Sib's NOTE of 07:54 (a meeting gives CNOT). The far end's
 kron (APFTarget). Barenco et al. (1995), "Elementary gates for quantum computation", for the route.
status: DEFINITIONS. Pure matrices; nothing here is of the world.
statement: in words.
 1. (M4) Matrices on two carriers, indexed by the pair of each carrier's side, first carrier first.
 2. (P0, P1, Xm, dg) On one carrier: the two corner projections, the exchange of the two sides, and the diagonal of two
    numbers.
 3. (ctrl) The turn V on the second carrier, controlled by the first: the unit where the first is on its first side, V
    where it is on its second.
 4. (cnot) The exchange on the second carrier, controlled by the first.
 5. (twoLevel) The two-level turn: V on the two basis vectors a and b, the unit on the others.
 6. (localGates, gates) The gates: every pair of one-carrier unitaries, one on each carrier, and CNOT.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
open Matrix

namespace APFOne.Universal

/-- 1. Matrices on two carriers. -/
abbrev M4 : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- 2. The projection on the first side. -/
def P0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- 2. The projection on the second side. -/
def P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- 2. The exchange of the two sides. -/
def Xm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- 2. The diagonal of two numbers. -/
def dg (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x, 0; 0, y]

/-- 3. The turn V on the second carrier, controlled by the first. -/
noncomputable def ctrl (V : Matrix (Fin 2) (Fin 2) ℂ) : M4 := APFTarget.kron P0 1 + APFTarget.kron P1 V

/-- 4. CNOT: the exchange on the second carrier, controlled by the first. -/
noncomputable def cnot : M4 := ctrl Xm

/-- 5. The two-level turn: V on the basis vectors a and b, the unit on the others. -/
def twoLevel (a b : Fin 2 × Fin 2) (V : Matrix (Fin 2) (Fin 2) ℂ) : M4 := fun p q =>
  if p = a then (if q = a then V 0 0 else if q = b then V 0 1 else 0)
  else if p = b then (if q = a then V 1 0 else if q = b then V 1 1 else 0)
  else if p = q then 1 else 0

/-- 6. The local gates: a one-carrier unitary on each carrier. -/
def localGates : Set M4 :=
  {M | ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ M = APFTarget.kron A B}

/-- 6. The gates: the local gates and CNOT. -/
def gates : Set M4 := insert cnot localGates

end APFOne.Universal
