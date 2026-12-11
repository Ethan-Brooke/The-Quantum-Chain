/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_count_worlds
title: In the residue world bills count the records kept and each distinction is served by its own record, yet family cost is not the number of records the family needs
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFB06_subadditivity_worlds (the residue world, in which the eight declared forms and both
 readings of 2026-11-13 hold). Thm_APFPaper1_familyCost_count (the three clauses and the availability
 clause). Thm_APFPaper5_K1_shared_cost_counting (seat 01WrrBvu: cost is a count where every finite set of
 records is a protocol). RULING_records_clause_2026-11-12, RULING_bill_is_a_sum_2026-11-13.
consumes_inputs: none as hypotheses. The world is supplied data.
statement: in APFB06.ResidueWorld, with each distinction needing its own record: (bill_counts_kept) every
 bill is the number of records the protocol keeps. (maint_eq_kept) what a protocol maintains is what it
 keeps. (serving_needs_own_record) a set of records sufficient for a distinction contains its record.
 (needed_pair_card) the pair dA, dB needs two records. (cost_exceeds_count) the pair costs more than the
 number of records it needs: 3 against 2. (not_available) no admitted protocol keeps exactly the records
 the pair needs: the availability clause fails.
reading: "family cost is the number of records the family needs" does not follow from the eight declared
 forms as encoded, with B06 read under both rulings, even when bills are counts of kept records and
 service is by a distinction's own record. What is missing is the availability clause.
not_claimed: independence from the physical inputs as the author means them; that the world is a physical
 context. No world is built here in which the eight declared forms and both readings hold and cost is a
 count; the builder seat's record model shows only that B05's floor holds there
 (APFB05.weighted_record_model_satisfies_floor).
-/
import Theorems.Thm_APFB06_subadditivity_worlds
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source

namespace APFB06.ResidueWorld

/-- The records a distinction needs: its own record. -/
def fam (d : Dist) : Finset Rc := {recOfB (d.val St.b)}

/-- What an admitted protocol keeps, as a finite set. -/
def keptP (p : {p : Pr // p ∈ protocols ()}) : Finset Rc := kept p.val

theorem bill_counts_kept (p : {p : Pr // p ∈ protocols ()}) :
    ((calibration () (wholeRes () p) : NNReal) : ℝ) = ((keptP p).card : ℝ) :=
  bill_eq_number_kept p.val

theorem maint_eq_kept (p : {p : Pr // p ∈ protocols ()}) :
    maint () p = (↑(keptP p) : Set Rc) := by
  ext r
  show keeps p.val r ↔ r ∈ kept p.val
  exact keeps_iff_mem_kept p.val r

theorem serving_needs_own_record (p : {p : Pr // p ∈ protocols ()}) (sigma : Set Rc) (d : Dist)
    (h : suff () p sigma d) : (↑(fam d) : Set Rc) ⊆ sigma := by
  intro r hr
  have hr' : r = recOfB (d.val St.b) := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

theorem needed_pair_card : (({dAd} ∪ {dBd} : Finset Dist).biUnion fam).card = 2 := by
  rw [Finset.union_biUnion, Finset.singleton_biUnion, Finset.singleton_biUnion]
  show (({Rc.ra} : Finset Rc) ∪ {Rc.rb}).card = 2
  decide

/-- The pair costs more than the number of records it needs. -/
theorem cost_exceeds_count :
    ((({dAd} ∪ {dBd} : Finset Dist).biUnion fam).card : ℝ) < cost ({dAd} ∪ {dBd}) := by
  rw [needed_pair_card, cost_pair]
  norm_num

/-- The availability clause fails at the pair: no admitted protocol keeps exactly its two records. -/
theorem not_available :
    ¬ ∃ p : {p : Pr // p ∈ protocols ()},
      keptP p = ({dAd} ∪ {dBd} : Finset Dist).biUnion fam ∧ ServesFam p ({dAd} ∪ {dBd}) := by
  intro h
  have hc : cost ({dAd} ∪ {dBd}) = ((({dAd} ∪ {dBd} : Finset Dist).biUnion fam).card : ℝ) :=
    familyCost_eq_card_of_available (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      keptP fam bill_counts_kept maint_eq_kept serving_needs_own_record ({dAd} ∪ {dBd}) h
  have hlt := cost_exceeds_count
  linarith

end APFB06.ResidueWorld
