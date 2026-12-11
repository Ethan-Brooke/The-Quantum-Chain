/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_pair_table_symm
title: Off the record-book side, the table of pair numbers meets K1's symmetry premise and has unit diagonal
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Thm_APFPaper1_pair_number_symm; Paper 5 Supplement v7.33:3037-3040 (K1).
consumes_inputs: none. CONDITIONAL on marks valued in a real algebra with the pair relation in both orders.
statement: (pairTable_form_symm) the form of the table of pair numbers is unchanged when its two arguments are
 exchanged. (pairTable_diag_one) every diagonal entry is 1.
not_claimed: that the form is nonnegative or faithful; the boundary-role isomorphism as a map; K1.
-/
import Theorems.Thm_APFPaper5_K1_mark_table
import Theorems.Thm_APFPaper1_pair_number_symm

set_option autoImplicit false
namespace APFPaper5.K1

universe u uA
variable {ι : Type u} [Fintype ι] {A : Type uA} [Ring A] [Algebra ℝ A]

theorem pairTable_form_symm (p : ι → A) (c : ι → ι → ℝ) (hp0 : ∀ i, p i ≠ 0)
    (hrel : ∀ i j, p i * p j * p i = c i j • p i) (x y : ι → ℝ) :
    tableForm c x y = tableForm c y x :=
  tableForm_symm c (APFPaper1.RecordBook.pair_table_symm p c hp0 hrel) x y

omit [Fintype ι] in
theorem pairTable_diag_one (p : ι → A) (c : ι → ι → ℝ) (hp0 : ∀ i, p i ≠ 0)
    (hidem : ∀ i, p i * p i = p i)
    (hrel : ∀ i j, p i * p j * p i = c i j • p i) : ∀ i, c i i = 1 :=
  fun i => APFPaper1.RecordBook.pair_number_self (p i) (c i i) (hp0 i) (hidem i) (hrel i i)

end APFPaper5.K1
