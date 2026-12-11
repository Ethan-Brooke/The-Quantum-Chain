/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFB07_declared_and_proposed_A2_and_BW_on_families_A2_agrees_where_some_family_is_admissible_declared_BW_gives_controlled_selection_realized_unique_up_to_symmetry
title: The declared and the proposed A2 and BW, read on an interface's families: A2 agrees with the proposed A2 where some family is admissible; the declared BW gives Regime R's controlled selection; and under the proposed forms the realized family is unique up to a symmetry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. APFB07a.A2Selection (Def_APF_B07a_DeclaredInput) and APFB07b.IsMinimum and BWUniqueMinimum
 (Def_APF_B07b_DeclaredInput), the declared forms, flagged NOT CERTIFIED by the audit of 2026-11-28. The proposed
 forms of 11-28 (Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTarget...): Admissible, cost, IsCheapestAmong,
 A2OverTargetFamilies, IsSymmetry, ControlledSelection, BWOverTargetFamilies. The fix-it plan, version 2, T7. The
 spine's B07b theorems take a unique minimum as hypotheses hmin and huniq; statement 1 gives those from A2 and BW.
status: Every statement is about SUPPLIED data. The proposed forms are proposed, not certified, and A2's target
 is held (record 94). Nothing here sets a target or certifies a form.
statement: in words.
 1. For any interfaces and configurations: the declared A2 and the declared BW together give, at each interface,
    that the realized configuration is a minimum and every minimum is it.
 2. Read on an interface's families (configurations are families of distinctions, admissible is the proposed
    Admissible, and cost is the sum of the members' costs, in reals): where every interface has an admissible
    family, the declared A2 holds exactly when the proposed A2 does.
 3. On the same reading, the declared BW gives the proposed BW's part (b), controlled selection, at every
    interface: the cheapest families form the one-element set of the unique minimum, carried to itself by the
    identity.
 4. Under the proposed A2 and controlled selection, at an interface with an admissible family, every cheapest
    admissible family is the image of the realized family under a symmetry of the interface. This is the
    proposed forms' counterpart of statement 1: unique up to a symmetry, in place of unique.
note: The converse of 3 fails: controlled selection allows a finite degeneracy carried by symmetries, which the
 declared BW forbids. Statement 4 is what the proposed forms give in its place. The proposed BW's part (a),
 NotEveryEqualSizeTie, is not given by the declared BW and is not used here. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Definitions.Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection

set_option autoImplicit false

namespace APFB07.DeclaredAndProposed

/-- 1. The declared A2 and BW give, at each interface, that the realized configuration is the unique
minimum, in the shape of the spine's hypotheses `hmin` and `huniq`. -/
theorem realized_is_the_unique_minimum {Interface : Type*} {Configuration : Interface → Type*}
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ)
    (realized : (i : Interface) → Configuration i)
    (hA2 : APFB07a.A2Selection originalAdmissible totalCost realized)
    (hBW : APFB07b.BWUniqueMinimum originalAdmissible totalCost) (i : Interface) :
    APFB07b.IsMinimum (originalAdmissible i) (totalCost i) (realized i) ∧
      ∀ H, APFB07b.IsMinimum (originalAdmissible i) (totalCost i) H → H = realized i := by
  have hmin : APFB07b.IsMinimum (originalAdmissible i) (totalCost i) (realized i) := hA2 i
  obtain ⟨G, _, hu⟩ := hBW i
  have hr : realized i = G := hu _ hmin
  exact ⟨hmin, fun H hH => (hu H hH).trans hr.symm⟩

open APFB07Target

/-- 2. On an interface's families, where every interface has an admissible family, the declared A2 holds
exactly when the proposed A2 does. -/
theorem a2Selection_iff_a2OverTargetFamilies {ι : Type} (I : ι → Interface ℝ)
    (realized : (i : ι) → Finset (I i).Dist) (hex : ∀ i, ∃ F, Admissible (I i) F) :
    APFB07a.A2Selection (fun i F => Admissible (I i) F) (fun i F => cost (I i) F) realized ↔
      A2OverTargetFamilies I realized :=
  ⟨fun h i _ => h i, fun h i => h i (hex i)⟩

/-- 3. On an interface's families, the declared BW gives controlled selection at every interface. -/
theorem controlledSelection_of_bwUniqueMinimum {ι : Type} (I : ι → Interface ℝ)
    (h : APFB07b.BWUniqueMinimum (fun i F => Admissible (I i) F) (fun i F => cost (I i) F)) (i : ι) :
    ControlledSelection (I i) (Admissible (I i)) := by
  intro _
  obtain ⟨G, hG, hu⟩ := h i
  refine ⟨{G}, Finset.singleton_nonempty G, fun F => ?_, fun F hF H hH => ?_⟩
  · rw [Finset.mem_singleton]
    exact ⟨fun e => e ▸ hG, fun hF => hu F hF⟩
  · rw [Finset.mem_singleton] at hF hH
    subst hF hH
    refine ⟨Equiv.refl _, ⟨fun _ => rfl, Equiv.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    exact Finset.map_refl

/-- 4. Under the proposed A2 and controlled selection, at an interface with an admissible family, every
cheapest admissible family is the image of the realized family under a symmetry. -/
theorem cheapest_is_realized_up_to_symmetry {ι : Type} (I : ι → Interface ℝ)
    (realized : (i : ι) → Finset (I i).Dist) (hA2 : A2OverTargetFamilies I realized) (i : ι)
    (hsel : ControlledSelection (I i) (Admissible (I i))) (hex : ∃ F, Admissible (I i) F)
    (G : Finset (I i).Dist) (hG : IsCheapestAmong (I i) (Admissible (I i)) G) :
    ∃ σ : (I i).Dist ≃ (I i).Dist, IsSymmetry (I i) σ ∧ (realized i).map σ.toEmbedding = G := by
  obtain ⟨M, _, hM, hsym⟩ := hsel hex
  exact hsym _ ((hM _).2 (hA2 i hex)) _ ((hM _).2 hG)

end APFB07.DeclaredAndProposed
