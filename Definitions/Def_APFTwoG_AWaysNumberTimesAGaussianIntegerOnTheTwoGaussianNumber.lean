/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_AWaysNumberTimesAGaussianIntegerOnTheTwoGaussianNumber
title: A way's number times a Gaussian integer, and a state of the mark world with its number so multiplied, restated
 on two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from Def_APFSib_AWaysNumberTimesAGaussianIntegerAndAStateOfTheMarkWorldWithItsNumberSoMultiplied by the
 table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 -> NumG,
 nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond the
 table: nothing. checks/RESTATEMENT_DIFF.txt shows every line.
status: DEFINITIONS (supplied, no premise).
statement: in words. 1. `gmul a b q`: a way's number q, each of its two parts (r + x i and y + z i) multiplied by the
 Gaussian integer a + b i. 2. `gmulSt a b x`: a state of the mark world, its six records as they are, its number so
 multiplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_MarkAndMakingOnTheTwoGaussianNumber

set_option autoImplicit false

namespace APFTwoG.KFiveReading

open APFPaper6.TurnRule3 APFTwoG.MarkWorld

/-- A way's number, each of its two parts multiplied by the Gaussian integer `a + b i`. -/
def gmul (a b : ℤ) (q : NumG) : NumG :=
  ⟨q.r * a - q.x * b, q.r * b + q.x * a, q.y * a - q.z * b, q.y * b + q.z * a⟩

/-- A state of the mark world, its records as they are, its number multiplied by `a + b i`. -/
def gmulSt (a b : ℤ) (x : St) : St := (x.1, gmul a b x.2)

end APFTwoG.KFiveReading
