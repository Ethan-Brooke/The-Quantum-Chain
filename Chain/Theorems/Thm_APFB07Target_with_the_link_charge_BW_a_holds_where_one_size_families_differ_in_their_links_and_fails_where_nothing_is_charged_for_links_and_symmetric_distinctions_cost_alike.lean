/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_with_the_link_charge_BW_a_holds_where_one_size_families_differ_in_their_links_and_fails_where_nothing_is_charged_for_links_and_symmetric_distinctions_cost_alike
title: With the link charge, BW (a) holds where two families of one size differ in what they pay for links, and fails where every distinction costs one amount and nothing is charged for links; in the tied-pair world it holds; and distinctions a symmetry carries one to another cost alike
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The definition node APFB07Target_TheLinkChargeAFamilyHoldingItsMembersJointlyPaysForTheLinksRecordAndA2AndBWUnderIt.
 The author, 2026-11-28 18:41 Pacific, "Yes, proceed" (option 2). Paper 0 v6.2.56 (pinned), line 3662 (C4) and line
 3337 (BW's countermodel). The ruling of 2026-11-28 that KProcess is read as the unitary closure.
status: PROVED of SUPPLIED data. Theorems 1, 2, 3 and 7 are for any interfaces and any cost type; 4 to 6 are of the
 tied-pair world, checked by decide.
statement: in words.
 1. With no link charge the price is the members' costs.
 2. Where every distinction costs one amount and nothing is charged for links, BW (a) fails.
 3. Where every distinction costs one amount, two families of one size in capacity with different link charges give
    BW (a), for a cost type where adding is cancellable.
 4 to 6. In the tied-pair world the family holding the tied pair costs 3 and an untied pair costs 2, so BW (a) holds;
    with no link charge it fails.
 7. Where every distinction is carried to every other by a symmetry of the interface, every distinction costs the
    same. This is the typed core of why making one distinction of a system dearer by hand does not fit quantum form,
    where the processes reach every pure state from every other; that the processes of a world give such symmetries
    is not typed here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheLinkChargeAFamilyHoldingItsMembersJointlyPaysForTheLinksRecordAndA2AndBWUnderIt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFB07Target

/-- 1. With no link charge the price is the members' costs. -/
theorem linkedCost_of_no_link {Cost : Type} [AddCommMonoid Cost] [LE Cost] (I : LinkedInterface Cost)
    (h0 : ∀ F, I.link F = 0) (F : Finset I.Dist) : linkedCost I F = cost I.toInterface F := by
  unfold linkedCost; rw [h0, add_zero]

/-- 2. Where every distinction of an interface costs one amount and nothing is charged for links, BW (a) fails. -/
theorem no_link_and_one_cost_fail_bw_a {Cost : Type} [AddCommMonoid Cost] [LE Cost] {ι : Type}
    (I : ι → LinkedInterface Cost) (μ : ι → Cost) (hμ : ∀ i d, (I i).eps d = μ i)
    (h0 : ∀ i F, (I i).link F = 0) : ¬ NotEveryEqualSizeTieL I := by
  rintro ⟨i, F, G, -, -, hc, hne⟩
  apply hne
  rw [linkedCost_of_no_link _ (h0 i), linkedCost_of_no_link _ (h0 i)]
  unfold cost
  simp only [hμ, Finset.sum_const, hc]

/-- 3. Where every distinction costs one amount, two families of one size in capacity with different link charges give BW (a). -/
theorem one_cost_and_two_link_charges_give_bw_a {Cost : Type} [AddCommMonoid Cost] [LE Cost]
    [IsLeftCancelAdd Cost] {ι : Type} (I : ι → LinkedInterface Cost) (i : ι) (μ : Cost)
    (hμ : ∀ d, (I i).eps d = μ) (F G : Finset (I i).Dist) (hF : InCapacityL (I i) F)
    (hG : InCapacityL (I i) G) (hc : F.card = G.card) (hl : (I i).link F ≠ (I i).link G) :
    NotEveryEqualSizeTieL I := by
  refine ⟨i, F, G, hF, hG, hc, fun h => hl ?_⟩
  unfold linkedCost cost at h
  simp only [hμ, Finset.sum_const, hc] at h
  exact add_left_cancel h

/-- 4. The tied-pair world meets BW (a): {0, 1} holds the tied pair and costs 3, {0, 2} costs 2. -/
theorem tied_pair_meets_bw_a : NotEveryEqualSizeTieL (fun _ : Unit => tiedPair) := by
  refine ⟨(), {0, 1}, {0, 2}, ?_⟩
  unfold InCapacityL linkedCost cost
  dsimp only [tiedPair]
  decide

/-- 5. The same world with no link charge fails BW (a). -/
theorem tied_pair_with_no_link_fails_bw_a : ¬ NotEveryEqualSizeTieL (fun _ : Unit => tiedPairNoLink) :=
  no_link_and_one_cost_fail_bw_a _ (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 6. The two prices. -/
theorem the_tie_is_what_the_pair_pays_beyond_its_members :
    linkedCost tiedPair {0, 1} = 3 ∧ linkedCost tiedPair {0, 2} = 2 := by
  unfold linkedCost cost
  dsimp only [tiedPair]
  decide

/-- 7. Where every distinction of an interface is carried to every other by a symmetry, every distinction costs
the same. So no distinction of one system can be made dearer than another by hand where the processes reach every
distinction from every other. -/
theorem symmetric_distinctions_cost_alike {Cost : Type} [AddCommMonoid Cost] [LE Cost] (I : Interface Cost)
    (htrans : ∀ d e : I.Dist, ∃ σ : I.Dist ≃ I.Dist, IsSymmetry I σ ∧ σ d = e) (d e : I.Dist) :
    I.eps d = I.eps e := by
  obtain ⟨σ, ⟨heps, -⟩, hσ⟩ := htrans d e
  rw [← hσ, heps]

end APFB07Target
