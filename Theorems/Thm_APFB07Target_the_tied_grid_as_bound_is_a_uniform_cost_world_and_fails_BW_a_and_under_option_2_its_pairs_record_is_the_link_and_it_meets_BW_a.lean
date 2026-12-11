/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_the_tied_grid_as_bound_is_a_uniform_cost_world_and_fails_BW_a_and_under_option_2_its_pairs_record_is_the_link_and_it_meets_BW_a
title: The tied grid, the grid half of the world of record, as bound is a uniform-cost world and fails BW (a); under option 2, with the pair's record at a place as the link where both ways are held, its prices are the records kept and it meets BW (a)
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The definition node APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld
 and the tied grid's own source data (recOfDn, wayRec, pairRec, recAt). The author, 2026-11-28 18:41 Pacific, option 2;
 19:01, "Proceed". Paper 0 v6.2.56 (pinned), lines 3337 and 3662.
status: PROVED of SUPPLIED data, the tied grid's own records, at every context and capacity named.
statement: in words.
 1 and 2. Each way's side, and each joint place, has its own record: the counts are the members and the joint places.
 3. Under option 2 a family's price is the number of records it keeps: its members' and the pair's at each place where
    it holds both ways.
 4. As bound, a family's price is the number of its distinctions' records, one each.
 5. So as bound the tied grid fails BW (a) at every context.
 6. Under option 2, at every context with capacity at least 3, it meets BW (a): the family holding both ways' sides at
    the origin costs 3, and the family of the first way's sides at the origin and at the next place costs 2.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld
import Theorems.Thm_APFB07Target_with_the_link_charge_BW_a_holds_where_one_size_families_differ_in_their_links_and_fails_where_nothing_is_charged_for_links_and_symmetric_distinctions_cost_alike

set_option autoImplicit false

namespace APFB07Target
open APFPaper6.TurnRule3

/-- 1. Each way's side has its own record: the members' records are as many as the members. -/
theorem tied_member_records_card (c : APFPaper6.TiedGrid.Ctx) (F : Finset (Bool × V3 × Bool)) :
    (tiedMemberRecs c F).card = F.card := by
  unfold tiedMemberRecs
  apply Finset.card_image_of_injective
  rintro ⟨w, p, s⟩ ⟨w', p', s'⟩ h
  simp only [APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt, Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨hw, hp, -, hs⟩ := h
  subst hw; subst hp; subst hs; rfl

/-- 2. The pair's records at the joint places are as many as the joint places. -/
theorem tied_link_records_card (c : APFPaper6.TiedGrid.Ctx) (F : Finset (Bool × V3 × Bool)) :
    (tiedLinkRecs c F).card = (jointPlaces F).card := by
  unfold tiedLinkRecs
  apply Finset.card_image_of_injective
  intro p p' h
  simp only [APFPaper6.TiedGrid.pairRec, Sum.inr.injEq, Prod.mk.injEq] at h
  exact h.1

/-- 3. Under option 2 the price of a family is the number of records it keeps: its members' and the pair's at each joint place. -/
theorem the_price_is_the_records_kept (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (F : Finset (Bool × V3 × Bool)) :
    linkedCost (tiedLinked c C) F = (tiedMemberRecs c F ∪ tiedLinkRecs c F).card := by
  rw [Finset.card_union_of_disjoint, tied_member_records_card, tied_link_records_card]
  · unfold linkedCost cost
    simp [tiedLinked]
  · rw [Finset.disjoint_left]
    intro r hr hr'
    unfold tiedMemberRecs at hr
    unfold tiedLinkRecs at hr'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hr'
    simp [APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec] at hp

/-- 4. As bound, the price of a family of distinctions is the number of their records: each distinction has its own. -/
theorem the_price_as_bound_is_the_records_kept (c : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (F : Finset APFPaper6.TiedGrid.Dn) :
    linkedCost (tiedAsBound c C) F = (F.image (APFPaper6.TiedGrid.recOfDn c)).card := by
  rw [Finset.card_image_of_injective]
  · unfold linkedCost cost
    simp [tiedAsBound]
  · rintro (⟨w, p, s⟩ | ⟨p, u⟩) (⟨w', p', s'⟩ | ⟨p', u'⟩) h <;>
      simp [APFPaper6.TiedGrid.recOfDn, APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec,
        APFPaper6.TwoWaysGrid.recAt] at h ⊢
    · obtain ⟨hw, hp, -, hs⟩ := h
      exact ⟨hw, hp, hs⟩
    · exact h

/-- 5. So as bound the tied grid is a uniform-cost world and fails BW (a). -/
theorem the_tied_grid_as_bound_fails_bw_a (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) :
    ¬ NotEveryEqualSizeTieL (fun _ : Unit => tiedAsBound c C) :=
  no_link_and_one_cost_fail_bw_a _ (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 6. Under option 2 it meets BW (a): both ways held at one place cost 3 with two members, two sides held apart cost 2. -/
theorem the_tied_grid_under_option_2_meets_bw_a (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (hC : 3 ≤ C) :
    NotEveryEqualSizeTieL (fun _ : Unit => tiedLinked c C) := by
  have h1 : jointPlaces ({(false, ⟨0, 0, 0⟩, false), (true, ⟨0, 0, 0⟩, false)} :
      Finset (Bool × V3 × Bool)) = {⟨0, 0, 0⟩} := by decide
  have h2 : jointPlaces ({(false, ⟨0, 0, 0⟩, false), (false, ⟨1, 0, 0⟩, false)} :
      Finset (Bool × V3 × Bool)) = ∅ := by decide
  have hc1 : linkedCost (tiedLinked c C)
      ({(false, ⟨0, 0, 0⟩, false), (true, ⟨0, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)) = 3 := by
    unfold linkedCost cost
    simp only [tiedLinked, h1]
    decide
  have hc2 : linkedCost (tiedLinked c C)
      ({(false, ⟨0, 0, 0⟩, false), (false, ⟨1, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)) = 2 := by
    unfold linkedCost cost
    simp only [tiedLinked, h2]
    decide
  refine ⟨(), ({(false, ⟨0, 0, 0⟩, false), (true, ⟨0, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)),
    ({(false, ⟨0, 0, 0⟩, false), (false, ⟨1, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)),
    ⟨fun _ _ => le_refl _, ?_⟩, ⟨fun _ _ => le_refl _, ?_⟩, ?_, ?_⟩
  · show linkedCost (tiedLinked c C) _ ≤ C
    rw [hc1]; exact hC
  · show linkedCost (tiedLinked c C) _ ≤ C
    rw [hc2]; omega
  · show ({(false, ⟨0, 0, 0⟩, false), (true, ⟨0, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)).card =
      ({(false, ⟨0, 0, 0⟩, false), (false, ⟨1, 0, 0⟩, false)} : Finset (Bool × V3 × Bool)).card
    decide
  · show linkedCost (tiedLinked c C) _ ≠ linkedCost (tiedLinked c C) _
    rw [hc1, hc2]; decide

end APFB07Target
