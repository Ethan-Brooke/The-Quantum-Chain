/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_AK5TargetOnTheJointTheChoiCornerFaithfulAndFullTheLocalIdentityExtensionTheMovesPositiveAtEveryReferenceAndTheTraceAccountedForTheSuppliedMovesOfAWay
title: A K5 target on the joint: the Choi corner faithful and full, the local identity extension, the moves positive
 at every reference, and the trace accounted for; the supplied moves of a way
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these" (Sib's list of 11:36, item 4: K5 and the far
 end, a target, M16). Drafted as the builder's B30 drafted K4's (rows 1567, 1568): a target to check or refute,
 not an input. Paper 5's clauses 29 to 32 (tensor-faithful same-type Choi corner; local identity extension; joint
 positivity preservation; normalization accounting). The corner's objects are the old world of record's
 (Def_APFOne_TheChoiCorner…, 2026-11-27: choiM, extOn, conjL, PosAtReference) and Sib's matrices of the joint at a
 place (relayM, sideM, firstM, secondM, cpart).
status: SUPPLIED definitions; no claim.
statement: K5Target Ms outs: (29) the Choi matrix tells maps of one way apart and every matrix of the joint is the
 Choi matrix of one; (30) a map of one way, extended by the identity on a reference of the same type, acts on a
 product as the map on the first factor; (31) every move in Ms, and each of a making's two outcomes, is positive at
 a reference of every finite type; (32) a making's two outcomes share out the trace, and every move keeps the trace
 up to a positive scale. wayMoves: the turn and the knock of a way, each as its conjugation. outcomes: a making's
 two outcomes, each the conjugation by the matrix that keeps that side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a trace, a weight or a
 share is a probability.
-/
import Theorems.Thm_APFOne_at_every_two_places_the_full_Choi_corner_is_tensor_faithful_and_a_map_of_one_way_is_completely_positive_exactly_when_its_Choi_matrix_is_positive
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

namespace APFSib.KFiveTarget

open APFOne.Choi APFSib.Place Matrix Complex

/-- 1. The K5 target, for a set of moves of one way and a making's two outcomes, each a map of one way. -/
def K5Target (Ms : Set (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ))
    (outs : Bool → (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  -- 29. The corner is tensor-faithful and full.
  (Function.Injective choiM ∧ Function.Surjective choiM) ∧
  -- 30. Local identity extension.
  (∀ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
    extOn (Fin 2) Φ (firstM A * secondM B) = firstM (Φ A) * secondM B) ∧
  -- 31. Joint positivity: the moves and the outcomes are positive at a reference of every finite type.
  ((∀ Φ ∈ Ms, ∀ (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ Φ) ∧
    ∀ (s : Bool) (κ : Type) [Fintype κ] [DecidableEq κ], PosAtReference κ (outs s)) ∧
  -- 32. Normalization accounting: the outcomes share out the trace; each move keeps it up to a positive scale.
  ((∀ X : Matrix (Fin 2) (Fin 2) ℂ, trace (outs true X) + trace (outs false X) = trace X) ∧
    ∀ Φ ∈ Ms, ∃ c : ℝ, 0 < c ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℂ, trace (Φ X) = (c : ℂ) * trace X)

/-- 2. The supplied moves of a way: the turn and the knock, each as its conjugation. -/
noncomputable def wayMoves : Set (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  {conjL relayM, conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ))}

/-- 3. A making's two outcomes: the conjugation by the matrix that keeps that side. -/
def outcomes (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := conjL (sideM s)

end APFSib.KFiveTarget
