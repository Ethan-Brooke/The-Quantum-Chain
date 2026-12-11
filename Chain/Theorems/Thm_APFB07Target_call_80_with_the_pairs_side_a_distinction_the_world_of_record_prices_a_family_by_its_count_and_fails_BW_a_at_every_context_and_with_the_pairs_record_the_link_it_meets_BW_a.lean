/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02;
 not gated, not reviewed, not released, not a live node)
name: APFB07Target_call_80_with_the_pairs_side_a_distinction_the_world_of_record_prices_a_family_by_its_count_and_fails_BW_a_at_every_context_and_with_the_pairs_record_the_link_it_meets_BW_a
title: Call 80, the tie, typed: if the pair's side is a distinction, the world of record prices every family of its distinctions by their number, its own bill agrees, and BW (a) fails at every context and capacity, at the one world and at the quarter-turn one world; if the pair's record is the link instead (option 2), the world of record meets BW (a)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The ruling record of 2026-12-02, call 80, as advised: "hold one pass; have what yes does to
 BW in the world of record typed first". The definition node APFB07Target_TheWorldOfRecordAsBound... (this pass).
 The one world's Reads and bill. BW (a) as NotEveryEqualSizeTieL (pass 286): at some interface two families in
 capacity with the same number of members are priced differently. The tied grid's theorems of 2026-11-28:
 no_link_and_one_cost_fail_bw_a, the_tied_grid_under_option_2_meets_bw_a.
status: PROVED of SUPPLIED data, the world of record's own records and bill, at every context and capacity named.
statement: (1) recOne_reads: each candidate distinction's record reads it, in the one world's sense (APFOne.Reads).
 (2) recOne_injective: distinct candidate distinctions have distinct records. (3) the price of a family as bound is
 the number of records it keeps. (4) the one world's own bill of those records is that price. (5) as bound the one
 world fails BW (a) at every context and capacity; (6) so does the quarter-turn one world. (7) under option 2, with
 the pair's record the link, the world of record meets BW (a) at its grid half for every capacity of at least 3.
note: What this gives call 80. With "yes" BW (a), worded as the proposed B07b counts members, fails in the world of
 record: every distinction has its own record and every record is priced alike, so any two families of one size are
 priced alike. BW's proposed form would then need another count. With "no" BW (a) holds, and B06 as typed in the world
 of record has to change: the occupant's carried grid distinction is the pair's side (APFOne.dGrid). The choice
 stays the author's. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheWorldOfRecordAsBoundAtEachContextItsGridReadingsAndMarksPlacesEachWithItsOwnRecordPricedOneRecordEach
import Theorems.Thm_APFB07Target_the_tied_grid_as_bound_is_a_uniform_cost_world_and_fails_BW_a_and_under_option_2_its_pairs_record_is_the_link_and_it_meets_BW_a

set_option autoImplicit false

namespace APFB07Target
open APFPaper6.TurnRule3

/-- 1. The record of each candidate distinction reads it, in the one world's own sense. -/
theorem recOne_reads (g : APFOne.Ctx) (d : OneDn g) : APFOne.Reads g (recOne g d) (readOne g d) := by
  rcases d with d | i
  · exact Or.inl ⟨d, rfl, rfl⟩
  · exact Or.inr ⟨i, rfl, rfl⟩

/-- 2. Distinct candidate distinctions have distinct records. -/
theorem recOne_injective (g : APFOne.Ctx) : Function.Injective (recOne g) := by
  rintro ((⟨w, p, s⟩ | ⟨p, u⟩) | i) ((⟨w', p', s'⟩ | ⟨p', u'⟩) | i') h <;>
    simp [recOne, APFPaper6.TiedGrid.recOfDn, APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec,
      APFPaper6.TwoWaysGrid.recAt] at h ⊢
  · obtain ⟨hw, hp, -, hs⟩ := h
    exact ⟨hw, hp, hs⟩
  · exact h
  · exact h

/-- 3. As bound, the price of a family is the number of records it keeps. -/
theorem the_one_worlds_price_as_bound_is_the_records_kept (g : APFOne.Ctx) (C : ℕ) (F : Finset (OneDn g)) :
    linkedCost (oneAsBound g C) F = (F.image (recOne g)).card := by
  rw [Finset.card_image_of_injective _ (recOne_injective g)]
  unfold linkedCost cost
  simp [oneAsBound]

/-- 4. The one world's own bill of those records is that price. -/
theorem the_worlds_bill_is_the_price_as_bound (g : APFOne.Ctx) (C : ℕ) (F : Finset (OneDn g)) :
    APFOne.calibration g (F.image (recOne g)) = ((linkedCost (oneAsBound g C) F : ℕ) : NNReal) := by
  rw [the_one_worlds_price_as_bound_is_the_records_kept]
  rfl

/-- 5. As bound, the one world fails BW (a) at every context and capacity. -/
theorem the_one_world_as_bound_fails_bw_a (C : ℕ) :
    ¬ NotEveryEqualSizeTieL (fun g : APFOne.Ctx => oneAsBound g C) :=
  no_link_and_one_cost_fail_bw_a _ (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 6. So does the quarter-turn one world, the world of the record under the tube form. -/
theorem the_quarter_turn_one_world_as_bound_fails_bw_a (C : ℕ) :
    ¬ NotEveryEqualSizeTieL (fun g : APFOne.Ctx => quarterAsBound g C) :=
  no_link_and_one_cost_fail_bw_a _ (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 7. Under option 2, with the pair's record the link, the world of record meets BW (a) at its grid half. -/
theorem under_option_2_the_world_of_record_meets_bw_a (C : ℕ) (hC : 3 ≤ C) :
    NotEveryEqualSizeTieL (fun g : APFOne.Ctx => tiedLinked g.1 C) := by
  have h := the_tied_grid_under_option_2_meets_bw_a APFOne.gOne.1 C hC
  unfold NotEveryEqualSizeTieL at h ⊢
  obtain ⟨_, F, G, hF, hG, hc, hne⟩ := h
  exact ⟨APFOne.gOne, F, G, hF, hG, hc, hne⟩

end APFB07Target
