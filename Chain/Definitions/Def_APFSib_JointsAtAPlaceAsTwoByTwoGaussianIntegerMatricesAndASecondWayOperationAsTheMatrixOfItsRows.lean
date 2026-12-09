/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-07; not gated, not reviewed)
name: APFSib_JointsAtAPlaceAsTwoByTwoGaussianIntegerMatricesAndASecondWayOperationAsTheMatrixOfItsRows
title: A joint at a place as a 2x2 Gaussian-integer matrix, and a second-way operation as the matrix of its rows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 473 (pass 442): `Joint2`, `opOn`, `actSecond`, `memberOn`, `numFirst`. For step 2e of the builder's
 PLAN of 2026-12-07 13:12. A direction; not a ruling.
status: SUPPLIED. Readings only: rows are the first way's headings, columns the second way's parts.
statement: in words. A joint read as a 2x2 Gaussian-integer matrix; a second-way operation read as the matrix of
 its two rows; a row and a matrix read back as numbers and a joint.
-/
import Definitions.Def_APFPaper5_K3_SteeringAtAPlaceTheFirstWaysNumberOfAJointAndTheFamilyASecondWaySideTestLeavesOnTheFirstWay
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace APFSib.JointsAsMatrices

open APFPaper6.TurnRule3

/-- A number's two Gaussian-integer parts, read as a row. -/
def rowOf (q : Num4) : Fin 2 → GaussianInt := ![⟨q.r, q.x⟩, ⟨q.y, q.z⟩]

/-- A joint as a matrix: row `0` is the first heading's second-way number, row `1` the second's. -/
def toM (J : APFPaper6.TwoWays.Joint2) : Matrix (Fin 2) (Fin 2) GaussianInt := Matrix.of ![rowOf J.1, rowOf J.2]

/-- The second-way operation `opOn A B` as the matrix whose rows are `A` and `B`. -/
def opM (A B : Num4) : Matrix (Fin 2) (Fin 2) GaussianInt := Matrix.of ![rowOf A, rowOf B]

/-- A row of a matrix read back as a number. -/
def numOfRow (v : Fin 2 → GaussianInt) : Num4 := ⟨(v 0).re, (v 0).im, (v 1).re, (v 1).im⟩

/-- A matrix read back as a joint. -/
def ofM (M : Matrix (Fin 2) (Fin 2) GaussianInt) : APFPaper6.TwoWays.Joint2 := (numOfRow (M 0), numOfRow (M 1))

end APFSib.JointsAsMatrices
