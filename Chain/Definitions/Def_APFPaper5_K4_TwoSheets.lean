/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K4_TwoSheets
title: A joint carrier with no shared quarter turn put in: two sheets, the mirror product, turns of each part, and the turn of both parts together
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:2058-2090 (Q4B: orientation-preserving and orientation-reversing embeddings;
 sign synchronization), 2213-2219 (orientation synchronization is load bearing; without it the domain is not
 the complex tensor product). Codebank graded_orientation_closure.py
 (check_T_orientation_parity_cocycle_criterion, check_T_double_cover_always_orients).
standing: a supplied MODEL. Nothing here is a declared input.
statement: jointZero, jointNeg, jointTurn and jointCost are the zero joint state, the reversal of every
 entry, the common turn of every joint component, and the sum of the four costs. pairAnti h k is the joint
 state of h with k read with its rates reversed: the mirror product. Sheets is a pair of joint states, one
 on each sheet. sheetsPair h k puts the product on the first sheet and the mirror product on the second.
 turnFirstBy and turnSecondBy turn the first part and the second part: they agree on the first sheet and
 are opposite on the second. coTurn C S is what turning both parts together does: a turn of the first
 sheet and nothing on the second. sheetsReading w w' reads the first sheet's record book with weights w
 and the second's with weights w'. transposeSecond w is the set of weights that reads on a product what
 w reads on the mirror product.
-/
import Definitions.Def_APFPaper5_K4_JointCarrier
import Definitions.Def_APFPaper5_K3_LinearOnTwoComponents

set_option autoImplicit false
namespace APFPaper5.K4

open APFPaper5.K3

/-- The zero joint state. -/
def jointZero : Joint := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Every entry reversed. -/
def jointNeg (p : Joint) : Joint := ⟨-p.x1, -p.y1, -p.x2, -p.y2, -p.x3, -p.y3, -p.x4, -p.y4⟩

/-- The common turn of every joint component. -/
def jointTurn (c s : ℝ) (p : Joint) : Joint :=
  ⟨c * p.x1 - s * p.y1, s * p.x1 + c * p.y1, c * p.x2 - s * p.y2, s * p.x2 + c * p.y2,
   c * p.x3 - s * p.y3, s * p.x3 + c * p.y3, c * p.x4 - s * p.y4, s * p.x4 + c * p.y4⟩

/-- The sum of the four costs of a joint state. -/
def jointCost (p : Joint) : ℝ :=
  p.x1 * p.x1 + p.y1 * p.y1 + p.x2 * p.x2 + p.y2 * p.y2 + p.x3 * p.x3 + p.y3 * p.y3 + p.x4 * p.x4 +
    p.y4 * p.y4

/-- The mirror product: the second state read with its rates reversed. -/
def pairAnti (h k : Held2) : Joint := pair h (rateFlip k)

/-- A joint state on each of two sheets. -/
@[ext] structure Sheets where
  sync : Joint
  anti : Joint

/-- The product on the first sheet and the mirror product on the second. -/
def sheetsPair (h k : Held2) : Sheets := ⟨pair h k, pairAnti h k⟩

/-- A turn of the first part. -/
def turnFirstBy (c s : ℝ) (p : Sheets) : Sheets := ⟨jointTurn c s p.sync, jointTurn c s p.anti⟩

/-- A turn of the second part: the same on the first sheet, the opposite on the second. -/
def turnSecondBy (c s : ℝ) (p : Sheets) : Sheets := ⟨jointTurn c s p.sync, jointTurn c (-s) p.anti⟩

/-- What turning both parts together does: a turn of the first sheet, nothing on the second. -/
def coTurn (C S : ℝ) (p : Sheets) : Sheets := ⟨jointTurn C S p.sync, p.anti⟩

/-- Sheetwise sum. -/
def sheetsAdd (p q : Sheets) : Sheets := ⟨jointAdd p.sync q.sync, jointAdd p.anti q.anti⟩

/-- Sheetwise scaling. -/
def sheetsSmul (r : ℝ) (p : Sheets) : Sheets := ⟨jointSmul r p.sync, jointSmul r p.anti⟩

/-- A reading of both record books. -/
def sheetsReading (w w' : RecordWeights) (p : Sheets) : ℝ :=
  linearRecord w p.sync + linearRecord w' p.anti

/-- The weights that read, on a product, what `w` reads on the mirror product. -/
def transposeSecond (w : RecordWeights) : RecordWeights :=
  ⟨w.d1, w.d2, w.d3, w.d4, w.u12, -w.v12, w.u13, w.v13, w.u23, w.v23, w.u14, w.v14, w.u24, w.v24,
   w.u34, -w.v34⟩

end APFPaper5.K4
