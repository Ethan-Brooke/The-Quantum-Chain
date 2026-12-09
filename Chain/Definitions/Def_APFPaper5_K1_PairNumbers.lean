/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_PairNumbers
title: The numbers hypothesis in both orders: every ordered pair of marks has a number
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author's ruling of 2026-11-12 ("Yes" to: retire symmetry as a separate hypothesis and state the
 numbers hypothesis in both orders). Paper 5 Supplement v7.33:3037-3040 (K1).
standing: a NAMED HYPOTHESIS of the K layer (NUMBERS), off the record-book side. It is not a declared input
 and no declared input produces it. A derivation is owed. On the record-book side the score is the adopted
 shared count (Def_APFPaper5_K1_SharedCount), not this predicate.
statement: PairNumbers p c says that for every ordered pair of marks the three-letter word p i, p j, p i is
 c i j times p i. Both orders are included because i and j range over all pairs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Defs

set_option autoImplicit false
namespace APFPaper5.K1

universe u uA
variable {ι : Type u} {A : Type uA} [Ring A] [Algebra ℝ A]

/-- Every ordered pair of marks has a number. -/
def PairNumbers (p : ι → A) (c : ι → ι → ℝ) : Prop :=
  ∀ i j, p i * p j * p i = c i j • p i

end APFPaper5.K1
