/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheTwoSingleKnocksOnRawArrays
title: The two single knocks on raw arrays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 14:27): "Yes and and then do anything reneging on your updated todo list", read as
 "remaining"; item M34 on the To-do Sheet. Seeker 318 (Closet beafa7e): answers stable under the two individual
 knocks. This seat's raw-joint packet (Closet 35e35de) for Raw.
status: definitions only.
statement: Supplied definitions.
 1. knockFirst A: the knock of the first member on a raw array, [[-A10, -A11], [A00, A01]].
 2. knockSecond A: the knock of the second member on a raw array, [[-A01, A00], [-A11, A10]].
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRawArrayOfTwoGaussianMembersItsDoubleTurnAndItsProductAndConjugateReadings

set_option autoImplicit false

namespace APFSib.RawSheets

/-- 1. The knock of the first member on a raw array. -/
def knockFirst (A : Raw) : Raw := ![![-(A 1 0), -(A 1 1)], ![A 0 0, A 0 1]]

/-- 2. The knock of the second member on a raw array. -/
def knockSecond (A : Raw) : Raw := ![![-(A 0 1), A 0 0], ![-(A 1 1), A 1 0]]

end APFSib.RawSheets
