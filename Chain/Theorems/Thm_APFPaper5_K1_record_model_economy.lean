/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_record_model_economy
title: In the record model, a distinction that needs a record of its own is not carried at the cost minimum when a family without it is available
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the adopted RECORDS clause (each distinction has its own records, each record its own cost, the bill
 is the sum; record-book side); Def_APFPaper5_K1_RecordModel. FOUNDATION_INPUTS B07a, A2, in written-out
 form only (see Thm_APFB05_A2_economy for the scope note).
consumes_inputs: none. CONDITIONAL INSTANCE in the supplied record model. A2 appears only as the written-out
 hypothesis hA2 on a supplied set of families; this does not certify a consumption of A2.
statement: (recordModel_extra_record_costs) if a distinction needs a record that the family S does not hold,
 and every record costs at least eps, adding it raises the family cost by at least eps.
 (recordModel_economy) so if the actual family is at the cost minimum of a set of families containing S, and
 eps is positive, the actual family is not S with that distinction added.
not_claimed: that a third direction of a held relation, a second sheet, or a record that sees the common turn
 needs a record of its own; that the smaller family is admissible; the physical statement of A2.
-/
import Definitions.Def_APFPaper5_K1_RecordModel
import Theorems.Thm_APFPaper5_K1_weighted_record_model
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper5.K1

universe u v
variable {ι : Type u} {Rec : Type v} [DecidableEq Rec] [DecidableEq ι]

theorem recordModel_extra_record_costs (w : Rec → NNReal) (fam : ι → Finset Rec) (eps : ℝ)
    (hw : ∀ a, eps ≤ (w a : ℝ)) (S : Finset ι) (d : ι) (hneeds : ¬ fam d ⊆ S.biUnion fam) :
    eps ≤ recordModelCost w fam (insert d S) - recordModelCost w fam S := by
  obtain ⟨a, had, haU⟩ := Finset.not_subset.mp hneeds
  rw [recordModelCost_eq, recordModelCost_eq, Finset.biUnion_insert]
  have hsub : insert a (S.biUnion fam) ⊆ fam d ∪ S.biUnion fam := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hxU
    · rw [hxa]
      exact Finset.mem_union_left _ had
    · exact Finset.mem_union_right _ hxU
  have hsum : ∑ x ∈ insert a (S.biUnion fam), (w x : ℝ) ≤
      ∑ x ∈ fam d ∪ S.biUnion fam, (w x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => NNReal.coe_nonneg _)
  rw [Finset.sum_insert haU] at hsum
  have hwa := hw a
  linarith

theorem recordModel_economy (w : Rec → NNReal) (fam : ι → Finset Rec) (eps : ℝ) (heps : 0 < eps)
    (hw : ∀ a, eps ≤ (w a : ℝ)) (families : Set (Finset ι)) (actual : Finset ι)
    (hA2 : actual ∈ families ∧
      ∀ a ∈ families, recordModelCost w fam actual ≤ recordModelCost w fam a)
    (S : Finset ι) (d : ι) (hSmem : S ∈ families) (hneeds : ¬ fam d ⊆ S.biUnion fam) :
    actual ≠ insert d S := by
  intro hact
  have hgap := recordModel_extra_record_costs w fam eps hw S d hneeds
  have hle := hA2.2 S hSmem
  rw [hact] at hle
  linarith

end APFPaper5.K1
