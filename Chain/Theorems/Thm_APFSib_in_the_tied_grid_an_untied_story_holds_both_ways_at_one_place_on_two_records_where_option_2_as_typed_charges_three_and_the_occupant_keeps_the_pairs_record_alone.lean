/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_in_the_tied_grid_an_untied_story_holds_both_ways_at_one_place_on_two_records_where_option_2_as_typed_charges_three_and_the_occupant_keeps_the_pairs_record_alone
title: In the tied grid, the untied story holds both ways' sides at one place on two records and the tied story on three; option 2 as typed charges three for both ways' sides at a place, whatever word holds them; and the occupant holds no way's side and keeps the pair's record alone
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 19:26 Pacific: "Read the builders note 1st". The builder's MSG_185
 (18:45) and MSG_186 (19:08), asking whether this seat reads the world of record's pair side, and the tied grid's
 members and link, the same way. The builder's rows 125 and 126 (passes 286 and 287), the RULING of 18:45 (option 2),
 and the tied grid's own source data and tie theorems (Def_APFPaper6_TheTieAsAWord, Def_APFPaper6_TiedGridSourceData,
 Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair).
status: Theorems about the world of record's own words and bill, and about the builder's tiedLinked as typed in pass
 287. Nothing in either is changed.
statement: in words.
 1. The untied story bills two records, its two ways' records, at every context and every pair of places.
 2. At the first context the untied story runs with both ways' sides at one place, ahead of the start.
 3. Under option 2 as typed (tiedLinked), the family of a side of each way at one place costs 3 at every place.
 4. The occupant holds no way's side: every member of tiedLinked reads false on it.
 5. The occupant's protocol keeps one record, the pair's.
note: With a_story_bills_three_records, 1 and 2 say that the world bills the tie, not two ways held at one place;
 3 says tiedLinked charges the place. 4 and 5 say the occupant's own record is not a member's record of tiedLinked
 and is kept at no joint place. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair
import Theorems.Thm_APFB07Target_the_tied_grid_as_bound_is_a_uniform_cost_world_and_fails_BW_a_and_under_option_2_its_pairs_record_is_the_link_and_it_meets_BW_a
import Definitions.Def_APFPaper6_TiedGridSourceData
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
namespace APFSib.LinkReading
open APFPaper6.TiedGrid

/-- 1. The untied story bills two records: the first way's and the second way's. -/
theorem an_untied_story_bills_two_records (c : Ctx) (p : V3) (s : Bool) (q : V3) (t : Bool) :
    calibration c (resource c (storyUntied c p s q t)) = 2 := by
  have h : resource c (storyUntied c p s q t) =
      {wayRec true (c.1 + 1, c.2 + 1) p s, wayRec false (c.1 + 1, c.2 + 1) q t} := by
    simp [resource, storyUntied, keptByFragments, keptFrag, kf]
  rw [h]
  simp [calibration, wayRec, APFPaper6.TwoWaysGrid.recAt]

/-- 2. At the first context both ways move along one axis, so the untied story runs with both ways' sides at one place. -/
theorem at_the_first_context_an_untied_story_holds_both_ways_at_one_place (p0 : V3) (rec0 : Rc → Bool) :
    ∃ y : St, Executes step
      (storyUntied (0, 0) (APFPaper6.MarkGrid.ahead 1 p0) true (APFPaper6.MarkGrid.ahead 1 p0) true).2
      (rec0, APFPaper6.TwoWaysGrid.pairF (APFPaper6.MarkGrid.onlyAt p0 ⟨1, 0, 1, 0⟩) (APFPaper6.MarkGrid.onlyAt p0 ⟨-1, 0, 1, 0⟩)) y :=
  (tying_changes_what_can_follow (0, 0) p0 rec0).1

/-- 3. Under option 2 as typed, a side of each way at one place costs 3, at every place. -/
theorem under_option_2_as_typed_both_ways_at_one_place_pay_three (c : Ctx) (C : ℕ) (q : V3) (s t : Bool) :
    APFB07Target.linkedCost (APFB07Target.tiedLinked c C) {(true, q, s), (false, q, t)} = 3 := by
  have hj : APFB07Target.jointPlaces ({(true, q, s), (false, q, t)} : Finset (Bool × V3 × Bool)) = {q} := by
    unfold APFB07Target.jointPlaces
    simp [Finset.filter_insert, Finset.filter_singleton]
  unfold APFB07Target.linkedCost APFB07Target.cost
  simp only [APFB07Target.tiedLinked, hj]
  rw [Finset.sum_pair (by simp)]
  simp

/-- 4. The occupant holds no way's side: every member of tiedLinked reads false on it. -/
theorem the_occupant_holds_no_ways_side (p0 : V3) (c : Ctx) (C : ℕ) (d : Bool × V3 × Bool) :
    (APFB07Target.tiedLinked c C).read d (occ p0) = false := by
  simp [readSide, occ, wayRec, pairRec]

/-- 5. The occupant's protocol keeps one record, the pair's. -/
theorem the_occupants_protocol_keeps_one_record (p0 : V3) : (keptP (0, 0) (pKeep p0)).card = 1 := by
  simp [keptP, pKeep, pRead, rdFr, keptByFragments, keptFrag, kf]

end APFSib.LinkReading
