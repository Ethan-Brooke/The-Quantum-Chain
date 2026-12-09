/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_RecordModel
title: The weighted record model of the ledger's family cost
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28:1763-1792 (ledger cost of a family; the interface term; "under protocol and
 bill factorization this valuation reduces to a sum") and 2502-2530 (support-independent resolution: exact
 witness supports, orthogonality, support-local additive accounting, charged carriage).
standing: a MODEL of the source vocabulary, not ledger data. A protocol is the finite set of records it
 maintains. Its bill is the sum of the costs of those records. A distinction is served when its own records
 are maintained. The Supplement lists additive accounting as a condition on an interface; it is not one of the
 declared inputs.
statement: recordModelCost w fam is the ledger's familyCost on that data.
-/
import Definitions.Def_APFPaper1_FamilyCost
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
namespace APFPaper5.K1

open APFPaper1.Source

universe u v
variable {ι : Type u} {Rec : Type v}

/-- The family cost of the weighted record model. -/
noncomputable def recordModelCost (w : Rec → NNReal) (fam : ι → Finset Rec) : Finset ι → ℝ :=
  familyCost (D := ι) (P := Finset Rec) (R := Finset Rec) (Record := Rec)
    (fun p => p) (fun r => ∑ a ∈ r, w a) (fun p => (↑p : Set Rec))
    (fun _ sigma d => (↑(fam d) : Set Rec) ⊆ sigma) (fun _ _ _ => True)

end APFPaper5.K1
