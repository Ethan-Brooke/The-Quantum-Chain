/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_AWaysTwoGaussianNumberReadAsTwoComplexNumbers
title: A way's two Gaussian numbers read as two complex numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)). FROM
 cpart, copied from Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt (row 1588) by the
 table; nothing else of that file.
status: SUPPLIED definition, as row 1588's (record 218 reads a way's number as its rank-one matrix through it).
statement: cpart q is the pair of complex numbers r + x i and y + z i.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace APFTwoG.Place

open Complex

/-- A way's two Gaussian numbers read as two complex numbers. -/
def cpart (q : NumG) : Fin 2 → ℂ := ![⟨q.r, q.x⟩, ⟨q.y, q.z⟩]

end APFTwoG.Place
