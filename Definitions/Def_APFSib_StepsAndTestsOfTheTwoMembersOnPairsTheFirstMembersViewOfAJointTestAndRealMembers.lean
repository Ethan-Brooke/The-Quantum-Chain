/-
APF Foundation Ledger — private research, Sib
name: APFSib_StepsAndTestsOfTheTwoMembersOnPairsTheFirstMembersViewOfAJointTestAndRealMembers
title: Steps and tests of the two members on pairs, the first member's view of a joint test, and real members
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 11:35, "Great proceed let's figure out"). Builder 544 (b) and 545: the far end's
 item (v), composites; a member's setting acting on the joint as Kronecker with the unit was supplied, not derived.
 The sums-of-pairs packet (Closet 50240d3, `APFSib.SumsOfPairs`).
status: definitions only.
statement: Supplied definitions.
 1. StepOnPairs F A B: a step F of the joint, additive, that acts on every pair member by member, the first by A and
    the second by B: F (pair x y) = pair (A x) (B y).
 2. TestOnPairs E A B: a joint test E that reads on every pair as the product of the members' readings, the first
    of A and the second of B: E read on pair x y is A read on x times B read on y.
 3. realMember a: a member whose two rings hold real numbers. Ym: the matrix [[0, -i], [i, 0]].
 4. seenBy E y: the first member's view of a joint test E at a fixed second member y, the two-by-two matrix whose
    entry (i, k) is the sum over j and l of conj(y j) E((i, j), (k, l)) y l.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMembersOfTwoRingsJoinedByPairsAndSumsOfPairsTheTwoLitJointAndFourSettings

set_option autoImplicit false

namespace APFSib.Locality

open Matrix Complex APFSib.SumsOfPairs
open scoped Kronecker

/-- 1. A step on pairs: additive, and on every pair it acts member by member. -/
def StepOnPairs (F : (J → ℂ) →+ (J → ℂ)) (A B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x y : Fin 2 → ℂ, F (pair x y) = pair (A *ᵥ x) (B *ᵥ y)

/-- 2. A test on pairs: on every pair it reads as the product of the members' readings. -/
def TestOnPairs (E : Matrix J J ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x y : Fin 2 → ℂ, jread (pair x y) E = lread x A * lread y B

/-- 3. A member whose rings hold real numbers. -/
def realMember (a : Fin 2 → ℝ) : Fin 2 → ℂ := fun j => (a j : ℂ)

/-- 3. The matrix [[0, -i], [i, 0]]. -/
def Ym : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- 4. The first member's view of a joint test E, at a fixed second member y. -/
noncomputable def seenBy (E : Matrix J J ℂ) (y : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k => ∑ j, ∑ l, star (y j) * E (i, j) (k, l) * y l

end APFSib.Locality
