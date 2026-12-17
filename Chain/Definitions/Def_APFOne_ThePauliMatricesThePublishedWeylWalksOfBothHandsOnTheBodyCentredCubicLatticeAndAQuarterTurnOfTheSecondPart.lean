/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 762; research, record 196)
name: APFOne_ThePauliMatricesThePublishedWeylWalksOfBothHandsOnTheBodyCentredCubicLatticeAndAQuarterTurnOfTheSecondPart
title: The Pauli matrices, the published Weyl walks of both hands on the body-centred cubic lattice, and a quarter
 turn of the second part
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:33 Pacific: "Agree ... Good, proceed", to this seat's order of 20:31,
 item 1: type the verified map between the round and the published walk, asked for by SEO's note as the Seeker
 relays it (Seeker 205C) and by Seeker 205B. The published walks: G. M. D'Ariano, "Physics without physics: the
 power of information-theoretical principles", arXiv:1701.06309, eq. (17), from D'Ariano and Perinotti, Phys. Rev. A
 90, 062106 (2014): A = u - i n·σ, with u± = cx cy cz ± sx sy sz, n± as there, σ+ = σ and σ- = σ transposed, where
 ci and si are cos and sin of the momentum's components (there written ki over the square root of three).
status: DEFINITIONS; research rows under record 196.
statement: (1) pX, pY, pZ: the Pauli matrices. (2) dpPlus: the published right-handed Weyl walk's symbol at a
 momentum. (3) dpMinus: the published left-handed one, on the transposed Pauli matrices. (4) frameQ: a quarter turn
 of the second part, diag(1, i).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWalksMapsAsMatricesTheRoundAndItsReverseTheDiracRoundCouplingTheTwoHandsByAMassAngleTheDiracHamiltonianAndItsEvolution
set_option autoImplicit false

namespace APFOne.WeylMatch

open APFOne.DiracWalk
open Matrix

/-- 1. The Pauli matrices. -/
def pX : M2 := !![0, 1; 1, 0]
/-- 1. -/
def pY : M2 := !![0, -Complex.I; Complex.I, 0]
/-- 1. -/
def pZ : M2 := !![1, 0; 0, -1]

/-- 2. The published right-handed Weyl walk at momentum k = (kx, ky, kz): u - i n·σ with
u = cx cy cz + sx sy sz and n = (sx cy cz - cx sy sz, cx sy cz + sx cy sz, cx cy sz - sx sy cz). -/
noncomputable def dpPlus (k : ℂ × ℂ × ℂ) : M2 :=
  (Complex.cos k.1 * Complex.cos k.2.1 * Complex.cos k.2.2 + Complex.sin k.1 * Complex.sin k.2.1 * Complex.sin k.2.2) •
      (1 : M2) -
    Complex.I • ((Complex.sin k.1 * Complex.cos k.2.1 * Complex.cos k.2.2 -
          Complex.cos k.1 * Complex.sin k.2.1 * Complex.sin k.2.2) • pX +
      (Complex.cos k.1 * Complex.sin k.2.1 * Complex.cos k.2.2 +
          Complex.sin k.1 * Complex.cos k.2.1 * Complex.sin k.2.2) • pY +
      (Complex.cos k.1 * Complex.cos k.2.1 * Complex.sin k.2.2 -
          Complex.sin k.1 * Complex.sin k.2.1 * Complex.cos k.2.2) • pZ)

/-- 3. The published left-handed Weyl walk at momentum k: u - i n·σ transposed with
u = cx cy cz - sx sy sz and n = (sx cy cz + cx sy sz, cx sy cz - sx cy sz, cx cy sz + sx sy cz). -/
noncomputable def dpMinus (k : ℂ × ℂ × ℂ) : M2 :=
  (Complex.cos k.1 * Complex.cos k.2.1 * Complex.cos k.2.2 - Complex.sin k.1 * Complex.sin k.2.1 * Complex.sin k.2.2) •
      (1 : M2) -
    Complex.I • ((Complex.sin k.1 * Complex.cos k.2.1 * Complex.cos k.2.2 +
          Complex.cos k.1 * Complex.sin k.2.1 * Complex.sin k.2.2) • pXᵀ +
      (Complex.cos k.1 * Complex.sin k.2.1 * Complex.cos k.2.2 -
          Complex.sin k.1 * Complex.cos k.2.1 * Complex.sin k.2.2) • pYᵀ +
      (Complex.cos k.1 * Complex.cos k.2.1 * Complex.sin k.2.2 +
          Complex.sin k.1 * Complex.sin k.2.1 * Complex.cos k.2.2) • pZᵀ)

/-- 4. A quarter turn of the second part: diag(1, i). -/
def frameQ : M2 := !![1, 0; 0, Complex.I]

end APFOne.WeylMatch
