/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFB06_held_relation_third_charge
title: Under the proposed reading of B06, an actual held family pays a third charge
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APFB06_HeldRelation.
consumes_inputs: B05 (hB05). B06 only in its PROPOSED reading (hrel : HeldRelationExists), which is not yet the
 declared input's Lean form.
statement: under B05 and the proposed reading, there are a context, a nonempty family S and a task r outside S
 with familyCost S + epsilon <= familyCost (insert r S), hence familyCost S < familyCost (insert r S).
not_claimed: any premium over separately realized singleton costs; any disturbance that defeats the pair.
-/
import Definitions.Def_APFB06_HeldRelation
import Theorems.Thm_APFB05_no_free_rider

set_option autoImplicit false
open APFPaper1.Source

theorem APFB06.held_relation_pays_third_charge
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop)
    (C epsilon : Context → ℝ)
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (hrel : APFB06.HeldRelationExists wholeResource calibration maintained sufficient usesToRealize
      tested C) :
    ∃ (g : Context) (S : Finset (D g)) (r : D g), S.Nonempty ∧ r ∉ S ∧
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) S + epsilon g ≤
        familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) (insert r S) ∧
      familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) S <
        familyCost (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) (insert r S) := by
  obtain ⟨g, S, r, hne, hr, ht, hS, hSr, hnew⟩ := hrel
  exact ⟨g, S, r, hne, hr,
    APFB05.relation_task_third_charge wholeResource calibration maintained sufficient
      usesToRealize tested C epsilon hB05 g S r ht hS hSr hnew,
    APFB05.relation_strictly_dearer wholeResource calibration maintained sufficient
      usesToRealize tested C epsilon hB05 g S r ht hS hSr hnew⟩
