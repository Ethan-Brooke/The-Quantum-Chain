/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_pooled_counts
title: Counts over pooled runs add
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:3037-3041 (K1, the completed ordered score), read as a count over runs.
consumes_inputs: none. A list of runs and a pass/fail reading of each run are supplied data.
statement: (passes_pooled) the number of passing runs in two pooled lists of runs is the sum of the two
 numbers. (size_pooled) the same for the number of runs.
not_claimed: that any preparation has a stable pass frequency; that pooled lists represent a physical
 mixture; any real-number or limiting statement.
-/
set_option autoImplicit false
namespace APFPaper5.K1

universe u

theorem passes_pooled {Run : Type u} (passes : Run → Bool) (A B : List Run) :
    (A ++ B).countP passes = A.countP passes + B.countP passes :=
  List.countP_append

theorem size_pooled {Run : Type u} (A B : List Run) : (A ++ B).length = A.length + B.length :=
  List.length_append

end APFPaper5.K1
