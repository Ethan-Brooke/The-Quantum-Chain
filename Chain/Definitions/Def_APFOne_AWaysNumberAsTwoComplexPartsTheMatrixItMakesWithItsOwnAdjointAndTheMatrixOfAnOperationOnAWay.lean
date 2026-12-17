/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 731; research, record 196)
name: APFOne_AWaysNumberAsTwoComplexPartsTheMatrixItMakesWithItsOwnAdjointAndTheMatrixOfAnOperationOnAWay
title: A way's number as two complex parts, the matrix it makes with its own adjoint, and the matrix of an operation
 on a way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:20 Pacific: "derive it", of RK1.
status: SUPPLIED definitions: amp (the two parts as complex numbers), ray (the matrix a number makes with its own
 adjoint), wordMatrix (the matrix of an operation on a way, its columns what it gives each heading's unit).
statement: amp; ray; wordMatrix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.TwoWays

namespace APFOne.RankOne

/-- A way's number as two complex parts: the part on the heading with the axis, and the part against it. -/
noncomputable def amp (q : Num4) : Fin 2 → ℂ := ![⟨(q.r : ℝ), (q.x : ℝ)⟩, ⟨(q.y : ℝ), (q.z : ℝ)⟩]

/-- The matrix a way's number makes with its own adjoint: its counts one and two at a time. -/
noncomputable def ray (q : Num4) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec (amp q) (star (amp q))

/-- The matrix of an operation on a way: its columns are what it gives the unit on each heading. -/
noncomputable def wordMatrix (A B : Num4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![amp A 0, amp B 0], ![amp A 1, amp B 1]]

end APFOne.RankOne
