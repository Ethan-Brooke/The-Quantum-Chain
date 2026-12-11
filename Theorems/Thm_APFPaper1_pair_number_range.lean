/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper1_pair_number_range
title: If words can be read backwards, marks read the same backwards, and a word against its reverse never scores negative, the pair number lies from 0 to 1
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:427-470 (closed-ledger internal adjoint; orientation reversal is the whole
 internal-adjoint burden). Thm_APFPaper1_pair_number_symm.
consumes_inputs: none. CONDITIONAL algebra in a real algebra. The reversal rev and its four laws are
 hypotheses, as is the positivity clause hpos.
statement: (pair_number_mem_unit_of_reverse) let p and q be repeatable with p * q * p = c • p. Let rev reverse
 products, respect differences, and fix p and q. If rev x * x = t • p always forces 0 ≤ t, then 0 ≤ c ≤ 1.
not_claimed: that the ledger supplies a reversal; that marks read the same backwards; the positivity clause.
 These are the reversal obligations the Supplement lists and they stay open.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper1.RecordBook

universe uA
variable {A : Type uA} [Ring A] [Algebra ℝ A]

theorem pair_number_mem_unit_of_reverse (p q : A) (c : ℝ) (rev : A → A)
    (hp : p * p = p) (hq : q * q = q) (hrel : p * q * p = c • p)
    (hmul : ∀ x y : A, rev (x * y) = rev y * rev x)
    (hsub : ∀ x y : A, rev (x - y) = rev x - rev y)
    (hrp : rev p = p) (hrq : rev q = q)
    (hpos : ∀ (x : A) (t : ℝ), rev x * x = t • p → 0 ≤ t) : 0 ≤ c ∧ c ≤ 1 := by
  have hqqp : q * (q * p) = q * p := by rw [← mul_assoc, hq]
  have hpqp : p * (q * p) = c • p := by rw [← mul_assoc]; exact hrel
  have hpqqp : p * q * (q * p) = c • p := by rw [mul_assoc p q (q * p), hqqp, hpqp]
  have h1 : rev (q * p) * (q * p) = c • p := by rw [hmul, hrp, hrq]; exact hpqqp
  have h2 : rev (p - q * p) * (p - q * p) = (1 - c) • p := by
    rw [hsub, hmul, hrp, hrq, mul_sub, sub_mul, sub_mul, hp, hrel, hpqp, hpqqp, sub_self,
      sub_zero, sub_smul, one_smul]
  have hc0 := hpos _ _ h1
  have hc1 := hpos _ _ h2
  exact ⟨hc0, by linarith⟩

end APFPaper1.RecordBook
