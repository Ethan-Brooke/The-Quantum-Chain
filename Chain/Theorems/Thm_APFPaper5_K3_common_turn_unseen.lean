/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_common_turn_unseen
title: A turn applied to both held components at once is unseen by every recombination record
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APFPaper5_K3_Recombination. Paper 5 Supplement v7.33:1660-1680 (Reversible ledger isometry) and
 1808-1832 (Global-phase kernel theorem). Thm_APFPaper5_K1_turn_structure (turns are additive and
 homogeneous); Thm_APFPaper5_K3_preservation_cost (turns leave cost unchanged).
consumes_inputs: none. CONDITIONAL on T being additive, homogeneous and cost-preserving. Each of the three was
 obtained earlier from the adopted hypotheses: additivity and homogeneity from score preservation and losing
 nothing, cost preservation from the two preservation clauses.
statement: (common_turn_unseen_by_recombination) if T is additive and homogeneous and leaves cost unchanged,
 then for all weights the recombination record of T x and T y equals that of x and y.
reading: the Supplement's "only the diagonal common action is record-null", for records that are costs of
 recombinations. It is a consequence here, not an assumption.
not_claimed: that every record is the cost of a recombination; that a turn applied to one component alone is
 seen (that is shown in a model in Thm_APFPaper5_K3_two_components).
-/
import Definitions.Def_APFPaper5_K3_Recombination

set_option autoImplicit false
namespace APFPaper5.K3

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem common_turn_unseen_by_recombination (cost : V → ℝ) (T : V → V)
    (hTadd : ∀ x y : V, T (x + y) = T x + T y)
    (hTsmul : ∀ (r : ℝ) (x : V), T (r • x) = r • T x)
    (hcost : ∀ x : V, cost (T x) = cost x) (a b : ℝ) (x y : V) :
    recombinationRecord cost a b (T x) (T y) = recombinationRecord cost a b x y := by
  unfold recombinationRecord
  rw [← hTsmul a x, ← hTsmul b y, ← hTadd, hcost]

end APFPaper5.K3
