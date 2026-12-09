/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_TheActionAtAPlaceOfAWordAsAGaussianMatrixTheSequenceItsPowersRunOnAndGaussianIntegersReadModuloFive
title: The action at a place of a word as a matrix of Gaussian integers, the sequence a two by two matrix's powers
 run on, and Gaussian integers read modulo five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:30 Pacific: "Proceed", to this seat's next step of
 22:28: type the density step of row 480. A direction; not a ruling. Row 480 (this seat, 22:21): the numbers words
 A and C leave at the origin. Mathlib's Gaussian integers (Zsqrtd, d = -1) and Zsqrtd.lift.
status: SUPPLIED definitions, each a typing choice of this seat. No world is touched.
statement: definitions only, and no claim.
 1. actionAt u v: the two by two matrix of Gaussian integers whose first column is u's two parts (r + i x, y + i z)
    and whose second is v's. With u and v what a word leaves at a place from e1 and from e2 there, it is the word's
    action at that place, read at that place only.
 2. seqP t d n: the sequence 0, 1, t, t^2 - d, ..., with each term t times the last less d times the one before.
    For a two by two matrix of trace t and determinant d, its n-th power is seqP t d n times it, less d times
    seqP t d (n - 1) times one.
 3. toFive: the Gaussian integers read modulo five, with i read as -2, whose square is -1 modulo five.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace APFOne.ActionAtAPlace

open APFPaper6.TurnRule3 (Num4)

/-- 1. The matrix whose columns are the two parts of `u` and of `v`. -/
def actionAt (u v : Num4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨u.r, u.x⟩, ⟨v.r, v.x⟩; ⟨u.y, u.z⟩, ⟨v.y, v.z⟩]

/-- 2. The sequence a two by two matrix's powers run on. -/
def seqP (t d : GaussianInt) : ℕ → GaussianInt
  | 0 => 0
  | 1 => 1
  | (n + 2) => t * seqP t d (n + 1) - d * seqP t d n

/-- 3. Gaussian integers read modulo five, with `i` read as `-2`. -/
def toFive : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨-2, by decide⟩

end APFOne.ActionAtAPlace
