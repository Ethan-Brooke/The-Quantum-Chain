/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheSesquilinearFormOfAJointTestAndOutcomesNonnegativeOnEveryPair
title: The sesquilinear form of a joint test, and outcomes nonnegative on every pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:34): "Check msgs then push ahead". His question of 13:15, "Does positivity come with
 additivity?", and this seat's packets 4790e09 (the joint tests fixed natively) and cdd96d9 (where the premises come
 from).
status: definitions only.
statement: Supplied definitions.
 1. sform E u v: the joint test E read between two joints, conj(u) times E v.
 2. PairsPhaseThenCoordinate E: four joint outcomes (the first member's phase outcome, the second member's ring) that
    read nought or more on every pair; whose sum over the phase outcome is the corner selection of the ring; and that
    read nought at every pair of the first member's blocked reference with any second member.
 3. PairsCoordinateThenPhase F: the same with the members' roles exchanged.
 4. crossView E z x0 and crossViewFirst E w y0: the two-by-two matrices through which E is read between pairs, the
    first with the first members fixed at z and x0, the second with the second members fixed at w and y0.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheExchangeOfTheTwoMembersAndTheAntisymmetricJoint

set_option autoImplicit false

namespace APFSib.PairsSuffice

open Matrix Complex APFSib.SumsOfPairs APFSib.NativeJointTests
open scoped Kronecker ComplexOrder

/-- 1. A joint test read between two joints. -/
def sform (E : Matrix J J ℂ) (u v : J → ℂ) : ℂ := star u ⬝ᵥ (E *ᵥ v)

/-- 2. Four outcomes, phase then coordinate, nonnegative on every pair. -/
def PairsPhaseThenCoordinate (E : Fin 2 → Fin 2 → Matrix J J ℂ) : Prop :=
  (∀ a b (x y : Fin 2 → ℂ), 0 ≤ jread (pair x y) (E a b)) ∧
  (∀ b, E 0 b + E 1 b = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b) ∧
  (∀ a b (y : Fin 2 → ℂ), jread (pair (blocked a) y) (E a b) = 0)

/-- 3. Four outcomes, coordinate then phase, nonnegative on every pair. -/
def PairsCoordinateThenPhase (F : Fin 2 → Fin 2 → Matrix J J ℂ) : Prop :=
  (∀ a b (x y : Fin 2 → ℂ), 0 ≤ jread (pair x y) (F a b)) ∧
  (∀ a, F a 0 + F a 1 = Qsel a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
  (∀ a b (x : Fin 2 → ℂ), jread (pair x (blocked b)) (F a b) = 0)

/-- 4. The test read between a pair with the second member varied and a pair of one first member. -/
noncomputable def crossView (E : Matrix J J ℂ) (z x0 : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l => ∑ i, ∑ k, star (z i) * E (i, j) (k, l) * x0 k

/-- 4. The test read between a pair with the first member varied and a pair of one second member. -/
noncomputable def crossViewFirst (E : Matrix J J ℂ) (w y0 : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k => ∑ j, ∑ l, star (w j) * E (i, j) (k, l) * y0 l

end APFSib.PairsSuffice
