/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_on_the_supplied_grid_the_tick_through_links_turned_by_the_difference_of_the_knock_counts_carries_the_number_of_a_field_of_families_knocked_place_by_place
title: On the supplied grid, the tick through links turned by the difference of the knock counts carries the
 number of a field of families knocked place by place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:12 Pacific: "proceed", to this seat's Next
 line: type the joins on the ring itself, which "would carry the seed up to the link and stop there". A
 direction; not a ruling. On file and used: this seat's file of 27 November, statement 4 (the tick through
 turned links carries a quarter turn made place by place), with its definitions of the tick through links,
 the turn at each place and the links that go with it; and this seat's file of today, statement 4 (the field's
 end, place by place).
status: PROVED, of the definitions on file. SUPPLIED: the tick through links is the supplied grid's, and the
 link is supplied. Nothing here derives a link, and the grid's rule is not shown to keep a field in step
 with its families (lead L18, off the chain).
statement: in words.
 1. With every ring held, where a field of the grid's numbers is in step with a field of families, the field
    turned at each place by a count of quarter turns is the number of the families with every ring at that
    place knocked that many times.
 2. So the tick through links, each link turned by the difference of the counts at its two ends, carries that
    number to the tick of the field as it was, turned at each place by its count.
note: What it shows. Where the seed meets the link. A knock made place by place on the rings is a turn made
 place by place on the grid's numbers (statement 1), and the grid's tick carries such a turn exactly when its
 links are turned by the difference between the two ends of each step (statement 2, by the file of 27
 November). Where the counts are alike at every place no link changes; that is on file from 27 November.
 WHAT IT DOES NOT SHOW. That there are links: they are supplied. What the families are after a tick: the
 tick is the grid's, on numbers. That this is a gauge group, or the gauge group of the papers. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_knocking_a_held_ring_is_one_of_the_namings_and_a_field_in_step_stays_in_step_when_each_place_is_knocked_its_own_number_of_times_and_its_number_turned_as_many_quarter_turns
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false

namespace APFSib.TheKnockAndTheLink

open LawsOfForm APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.Links
open APFPaper5.K1.SideAndRing (held knock)

/-- **1. With every ring held, a field in step with a field of families, turned at each place by a count of
quarter turns, is the number of the families with every ring at that place knocked that many times.** -/
theorem a_field_in_step_turned_at_each_place_is_the_number_of_its_families_with_every_ring_there_knocked_as_many_times
    (g : V3 → ZMod 4) (F : V3 → Num4) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    turnAtEach g F = fun p =>
      numT (tallyOf ((FF p).map fun c => (knock^[(g p).val] c.1, knock^[(g p).val] c.2))) := by
  funext p
  exact APFSib.TheKnockIsANaming.the_fields_end_place_by_place_a_field_in_step_stays_in_step_when_each_place_is_knocked_its_own_number_of_times_and_its_number_is_turned_as_many_quarter_turns
    F FF (fun p => (g p).val) hs hF p

/-- **2. So the tick through links, each turned by the difference of the counts at its two ends, carries that
number to the tick of the field as it was, turned at each place by its count.** -/
theorem the_tick_through_links_turned_by_the_difference_of_the_counts_carries_the_number_of_the_families_knocked_place_by_place
    (k : Fin 3) (g lnk : V3 → ZMod 4) (F : V3 → Num4) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, held c.1 ∧ held c.2) (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    tickThrough k (turnLinks k g lnk)
        (fun p => numT (tallyOf ((FF p).map fun c => (knock^[(g p).val] c.1, knock^[(g p).val] c.2)))) =
      turnAtEach g (tickThrough k lnk F) := by
  rw [← a_field_in_step_turned_at_each_place_is_the_number_of_its_families_with_every_ring_there_knocked_as_many_times
    g F FF hs hF]
  exact the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk F

end APFSib.TheKnockAndTheLink
