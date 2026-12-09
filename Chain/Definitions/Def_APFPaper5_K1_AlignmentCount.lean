/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_AlignmentCount
title: Counting two alignments of one family of distinctions: the side of each distinction, the overlap, and the numbers of agreements and oppositions
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-13 17:53 HST ("Yes, record is an alignment of distinctions"), on the
 question whether a counted record is held on a side. FOUNDATION_INPUTS B02 (every distinction takes both
 values). Thm_APFPaper5_K1_oriented_count.
standing: definitions for a supplied MODEL of that ruling: an alignment of a family gives each distinction
 of the family one of its two sides.
statement: side b is 1 for one side and -1 for the other. For two alignments v and w of a family S,
 overlapOn S v w is the sum over S of the products of the sides; agreeOn S v w is the number of distinctions
 of S on which the two take the same side; opposeOn S v w is the number on which they take opposite sides.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
namespace APFPaper5.K1

/-- The side of a distinction, as a sign. -/
def side (b : Bool) : ℝ := if b then 1 else -1

/-- The sum over the family of the products of the two sides. -/
def overlapOn {D : Type*} (S : Finset D) (v w : D → Bool) : ℝ := ∑ d ∈ S, side (v d) * side (w d)

/-- The number of distinctions of the family on which the two alignments take the same side: one for each
such distinction, summed over the family. -/
def agreeOn {D : Type*} (S : Finset D) (v w : D → Bool) : ℝ := ∑ d ∈ S, if v d = w d then 1 else 0

/-- The number of distinctions of the family on which the two alignments take opposite sides. -/
def opposeOn {D : Type*} (S : Finset D) (v w : D → Bool) : ℝ := ∑ d ∈ S, if v d = w d then 0 else 1

end APFPaper5.K1
