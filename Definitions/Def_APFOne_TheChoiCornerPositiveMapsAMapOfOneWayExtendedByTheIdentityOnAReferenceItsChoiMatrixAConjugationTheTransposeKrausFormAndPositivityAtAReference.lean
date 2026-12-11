/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheChoiCornerPositiveMapsAMapOfOneWayExtendedByTheIdentityOnAReferenceItsChoiMatrixAConjugationTheTransposeKrausFormAndPositivityAtAReference
title: The Choi corner. A positive map; the column read for peeling a positive map; a map of the first way with a reference of any finite type left as it was; a map of one way extended to the joint by the identity on a reference; its Choi matrix; a conjugation; the transpose; Kraus form; positive at a reference; positive on the corner
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 20:54 Pacific: "Proceed as advised on the seven", of TEE_UP_calls_37_to_43, whose
 advice on call 42 was that the builder type the Choi corner at every two places and fold it in (RULING_calls_37_to_43,
 2026-11-27). Paper 5 Supplement v7.33, lines 2448 to 2466 (the blockwise Choi criterion: an ancilla of dimension
 n_max is enough) and 2722 to 2732 (the Choi-faithful same-type reference theorem). Sib's matrices of the joint at a
 place (Ix, firstM, secondM, toC) and the joint with a reference of the same type (choiJoint, singlet).
status: SUPPLIED definitions. Nothing is derived from the inputs. Positivity is read on the weight form, with the map
 self-adjoint. The maps of one way are its complex-linear maps on its two-by-two complex matrices.
statement: in words.
 1. IsPosOn M: M is its own adjoint and, for every u, the weight form of u with M applied to u is at least nought.
 2. peelVec M i: the i-th column of M over the square root of its i-th diagonal entry.
 3. firstOn κ A: A acting on the first way, a reference of finite type κ left as it was.
 4. extOn κ Φ: the map Φ of one way extended to the first way with a reference of type κ, the identity on the
    reference.
 5. choiM Φ: the Choi matrix, at the corner of index (a, c), (b, d) the (a, b) entry of what Φ makes of the unit
    of (c, d).
 6. conjL W: X goes to W X W-adjoint. transL: X goes to its transpose.
 7. KrausForm Φ: Φ is a sum of four conjugations.
 8. PosAtReference κ Φ: the extension of Φ with a reference of type κ keeps every positive map positive.
    CornerPositive Φ: the same, with a reference of the same type as the way.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here says a weight, a state or a share is a probability.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
open Matrix Complex APFSib.Place

namespace APFOne.Choi

/-- 1. A positive map. -/
def IsPosOn {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  Mᴴ = M ∧ ∀ u : ι → ℂ, 0 ≤ (star u ⬝ᵥ (M *ᵥ u)).re

/-- 2. The column read for peeling. -/
noncomputable def peelVec {ι : Type} (M : Matrix ι ι ℂ) (i : ι) : ι → ℂ :=
  fun j => M j i / (Real.sqrt (M i i).re : ℂ)

/-- 3. A map of the first way, a reference of type `κ` left as it was. -/
def firstOn (κ : Type) [DecidableEq κ] (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ :=
  Matrix.of fun i j => A i.1 j.1 * (1 : Matrix κ κ ℂ) i.2 j.2

/-- 4. A map of one way extended by the identity on a reference of type `κ`. -/
def extOn (κ : Type) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ :=
  Matrix.of fun i j => ∑ a : Fin 2, ∑ b : Fin 2, M (a, i.2) (b, j.2) * Φ (single a b 1) i.1 j.1

/-- 5. The Choi matrix of a map of one way. -/
def choiM (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Matrix Ix Ix ℂ :=
  Matrix.of fun i j => Φ (single i.2 j.2 1) i.1 j.1

/-- 6. A conjugation. -/
def conjL (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := W * X * Wᴴ
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

/-- 6. The transpose. -/
def transL : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Xᵀ
  map_add' := transpose_add
  map_smul' c X := transpose_smul c X

/-- 7. Kraus form. -/
def KrausForm (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ W : Ix → Matrix (Fin 2) (Fin 2) ℂ, ∀ X, Φ X = ∑ k, W k * X * (W k)ᴴ

/-- 8. Positive at a reference of type `κ`. -/
def PosAtReference (κ : Type) [Fintype κ] (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ, IsPosOn M → IsPosOn (extOn κ Φ M)

/-- 8. Positive on the corner. -/
def CornerPositive (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  PosAtReference (Fin 2) Φ

end APFOne.Choi
