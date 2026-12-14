/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_K1OnRecordsOnNRingsTheCoordinateEachOutputReadsTheUnitNumberOfAnOutputAndK1sTableOnRecordsReadOnTwoNumbersThroughTheirOutputs
title: For K1 on records on n rings: the coordinate each output reads of a number, the unit number of an output,
 and K1's table on records read on two numbers through their outputs
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 07:07 ("1"), to Sib's offer of 07:06: K1 on records, the gap K1's end on
 n rings (Closet 05cbd6b) leaves open. Built on the master's K1 table on records (Def_APFPaper5_K1_MarkTable:
 tableForm, atomTable; the table of the costs of records two outputs are both party to, ruling B and call 16 as
 rows 391 and 393 read them) and on numbers on the n rings as K2's readout reads them (record 165).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. An output of the occupant's n rings is a ring and one of its two marks: false for mark 3,
 true for mark 7 (the master's numN reads a way's number as mark 3's sign plus i times mark 7's).
 1. outCoord z o: the real coordinate output o reads of a number z on the n rings: mark 3 reads the real part of
    its ring's number, mark 7 the imaginary part.
 2. outUnit o: the unit number of output o: one on its ring, for mark 3, and i on its ring, for mark 7.
 3. recordForm w mark e p: K1's table on records (records with costs w, output o party to record a when
    mark o a) read on two numbers e and p through the coordinates their outputs read.
note: The records here are the costed records of K1's table (ruling B, call 16, B06's cost), the ones rows 391
 and 393 type. That they are the records of record 153 is not said here. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APFPaper5_K1_MarkTable

set_option autoImplicit false

namespace APFSib.K1OnRecords

variable {n : ℕ}

/-- 1. The real coordinate an output reads of a number on the n rings: mark 3 (`false`) the real part of its
ring's number, mark 7 (`true`) the imaginary part. -/
noncomputable def outCoord (z : Fin n → ℂ) : Fin n × Bool → ℝ :=
  fun o => if o.2 then (z o.1).im else (z o.1).re

/-- 2. The unit number of an output: one on its ring for mark 3, `i` on its ring for mark 7. -/
noncomputable def outUnit (o : Fin n × Bool) : Fin n → ℂ :=
  Pi.single o.1 (if o.2 then Complex.I else 1)

/-- 3. K1's table on records read on two numbers through the coordinates their outputs read. -/
noncomputable def recordForm {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool)
    (e p : Fin n → ℂ) : ℝ :=
  APFPaper5.K1.tableForm (APFPaper5.K1.atomTable w mark) (outCoord e) (outCoord p)

end APFSib.K1OnRecords
