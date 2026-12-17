/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples
title: A way's number as two whole Gaussian numbers, one for each heading; their sum and whole multiples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?". The builder's tee-up of 17:17 ("the D0 call
 reviewed"), advice (1): restate the K4 and K5 ends on two Gaussian numbers per heading, as the ends were restated on
 9 December (row of APFPlace.TwoGaussian), so that the turn rule's three product rulings leave by theorem (record 147).
 D0 (options report of 9 December, step 1; Sib's side note 002): the number at a place is two whole Gaussian
 numbers, one per heading, grounded by call 8 (record 141: two modulators are the number at a point), not by the
 turn rule's four-part number.
status: SUPPLIED definitions. The typing choice: a way's number is four whole numbers read as two whole Gaussian
 numbers, r + x i on the first heading and y + z i on the second (Sib 539: the world's pair is the Gaussian product on
 each pair of headings; row 1660: cpart reads the same two). The parts keep the names r, x, y, z of the four-part
 number, part for part, so that every restated proof is the original's text with the names of the table below; the
 names carry no reading of axes. This file has no product of two numbers: the turn rule's quaternion product
 (qmul), and the three rulings that ground it (19 Nov 05:17, 19 Nov 07:30, 20 Nov 13:10), are not here.
statement: NumG is a way's number, two whole Gaussian numbers. gadd adds two numbers part by part; gscale multiplies
 one by a whole number. first and second read off the Gaussian number on each heading.
note: The restatement table, applied to every file the K4 and K5 ends reach through the number: Num4 → NumG,
 nadd → gadd, nscale → gscale, and the namespaces APFPaper6.{MarkWorld, TwoWays, MarkGrid, TwoWaysGrid},
 APFOne.{TheK4Target, GridK4}, APFSib.{MoveGivenRecords, KFiveReading, TheTwoWayGridFromOne, TheTurnsScale} moved
 under APFTwoG. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace APFTwoG

/-- A way's number: two whole Gaussian numbers, `r + x i` on the first heading and `y + z i` on the second. -/
@[ext] structure NumG where
  r : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

/-- A number multiplied by the whole number `c`. -/
def gscale (c : ℤ) (q : NumG) : NumG := ⟨c * q.r, c * q.x, c * q.y, c * q.z⟩

/-- Two numbers added, heading by heading. -/
def gadd (p q : NumG) : NumG := ⟨p.r + q.r, p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- The Gaussian number on the first heading. -/
def NumG.first (q : NumG) : GaussianInt := ⟨q.r, q.x⟩

/-- The Gaussian number on the second heading. -/
def NumG.second (q : NumG) : GaussianInt := ⟨q.y, q.z⟩

end APFTwoG
