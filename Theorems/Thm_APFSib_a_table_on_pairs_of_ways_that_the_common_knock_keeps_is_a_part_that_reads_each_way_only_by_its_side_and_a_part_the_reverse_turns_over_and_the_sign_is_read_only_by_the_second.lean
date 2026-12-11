/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_a_table_on_pairs_of_ways_that_the_common_knock_keeps_is_a_part_that_reads_each_way_only_by_its_side_and_a_part_the_reverse_turns_over_and_the_sign_is_read_only_by_the_second
title: Where the strip bears on a count. A table on pairs of unit ways that the common knock keeps is, taken
 twice, a part that the reverse keeps and a part that the reverse turns over. The first reads each way only by
 its side; the second is the only one that reads a way's sign. That the reverse turns every reading over says
 exactly that the first part is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 15:31 Pacific: "l would like to see the mobious strip brought into
 this more forlly". A direction, NOT a ruling. The builder's MSG_builder_053 of 15:46, point 5: his second
 condition of pass 367, that the reverse of a way carries minus its number in a count, "is where it would
 bear". This seat's definitions of 1 December (unit ways, the knock, the reverse, the overlap, the agreement),
 imported. The builder's pass 367 is not imported.
status: PROVED, of any whole-number table on pairs of unit ways with the one hypothesis that the common knock
 keeps it. NOT shown and not claimed: that a count where ways meet is such a table; that its first part is
 nought. Statement 6 shows a table the common knock keeps whose first part is not nought, so the hypothesis
 does not give it. No form of an input is typed or proposed.
statement: in words. A unit way's reverse is the way with both outputs crossed: the same side, with the sign
 turned. Its knock is on the other side.
 1. (two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way) Two knocks of a unit
    way are its reverse. The reverse of the reverse is the way. The knock and the reverse go in either order.
 2. (a_table_the_common_knock_keeps_is_kept_by_reversing_both_ways) A table the common knock keeps is kept by
    reversing both ways.
 3. (the_part_the_reverse_keeps_reads_each_way_only_by_its_side_and_the_common_knock_keeps_it) The table's
    reading of a way, added to its reading of the reverse: reversing either way leaves it as it was, and the
    common knock keeps it.
 4. (the_part_the_reverse_turns_over_is_turned_over_by_reversing_either_way_and_the_common_knock_keeps_it) The
    table's reading of a way, less its reading of the reverse: reversing either way turns it over, and the
    common knock keeps it.
 5. (twice_the_table_is_the_two_parts_together_and_the_reverse_turns_every_reading_over_exactly_when_the_first_part_is_nought)
    Twice the table is the two parts together. The reverse turns every reading over exactly when the first
    part is nought everywhere.
 6. (the_agreement_is_kept_by_the_common_knock_its_first_part_is_two_for_each_pair_on_a_heading_and_its_second_part_is_the_overlap)
    The agreement of 1 December is kept by the common knock. Its first part is two for every pair of ways on
    one heading: it counts ways and reads no side and no sign. Its second part is the overlap.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.TheStripSplitsACount

open APFSib.UnitWays

/-- Statement 1. -/
theorem two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way (w : UWay) :
    knockU (knockU w) = oppU w ∧ oppU (oppU w) = w ∧ oppU (knockU w) = knockU (oppU w) := by
  rcases w with ⟨h, a, b⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [knockU, oppU]

/-- Statement 2. -/
theorem a_table_the_common_knock_keeps_is_kept_by_reversing_both_ways
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (w w' : UWay) :
    P (oppU w) (oppU w') = P w w' := by
  rw [← (two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way w).1,
    ← (two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way w').1, hk, hk]

/-- Statement 3. -/
theorem the_part_the_reverse_keeps_reads_each_way_only_by_its_side_and_the_common_knock_keeps_it
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (w w' : UWay) :
    P (oppU w) w' + P (oppU (oppU w)) w' = P w w' + P (oppU w) w' ∧
      P w (oppU w') + P (oppU w) (oppU w') = P w w' + P (oppU w) w' ∧
      P (knockU w) (knockU w') + P (oppU (knockU w)) (knockU w') = P w w' + P (oppU w) w' := by
  have h2 := a_table_the_common_knock_keeps_is_kept_by_reversing_both_ways P hk
  have e := two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way
  refine ⟨?_, ?_, ?_⟩
  · rw [(e w).2.1]; ring
  · have a1 : P w (oppU w') = P (oppU w) w' := by
      have := h2 (oppU w) w'
      rw [(e w).2.1] at this
      exact this
    rw [a1, h2 w w']; ring
  · rw [(e w).2.2, hk, hk]

/-- Statement 4. -/
theorem the_part_the_reverse_turns_over_is_turned_over_by_reversing_either_way_and_the_common_knock_keeps_it
    (P : UWay → UWay → ℤ) (hk : ∀ w w', P (knockU w) (knockU w') = P w w') (w w' : UWay) :
    P (oppU w) w' - P (oppU (oppU w)) w' = -(P w w' - P (oppU w) w') ∧
      P w (oppU w') - P (oppU w) (oppU w') = -(P w w' - P (oppU w) w') ∧
      P (knockU w) (knockU w') - P (oppU (knockU w)) (knockU w') = P w w' - P (oppU w) w' := by
  have h2 := a_table_the_common_knock_keeps_is_kept_by_reversing_both_ways P hk
  have e := two_knocks_of_a_unit_way_are_its_reverse_and_the_reverse_of_the_reverse_is_the_way
  refine ⟨?_, ?_, ?_⟩
  · rw [(e w).2.1]; ring
  · have a1 : P w (oppU w') = P (oppU w) w' := by
      have := h2 (oppU w) w'
      rw [(e w).2.1] at this
      exact this
    rw [a1, h2 w w']; ring
  · rw [(e w).2.2, hk, hk]

/-- Statement 5. -/
theorem twice_the_table_is_the_two_parts_together_and_the_reverse_turns_every_reading_over_exactly_when_the_first_part_is_nought
    (P : UWay → UWay → ℤ) :
    (∀ w w', 2 * P w w' = (P w w' + P (oppU w) w') + (P w w' - P (oppU w) w')) ∧
      ((∀ w w', P (oppU w) w' = -P w w') ↔ ∀ w w', P w w' + P (oppU w) w' = 0) := by
  refine ⟨fun w w' => by ring, ⟨fun h w w' => by rw [h w w']; ring, fun h w w' => by linarith [h w w']⟩⟩

/-- Statement 6. -/
theorem the_agreement_is_kept_by_the_common_knock_its_first_part_is_two_for_each_pair_on_a_heading_and_its_second_part_is_the_overlap
    (w w' : UWay) :
    agreeU (knockU w) (knockU w') = agreeU w w' ∧
      agreeU w w' + agreeU (oppU w) w' = (if w.1 = w'.1 then 2 else 0) ∧
      agreeU w w' - agreeU (oppU w) w' = overlapU w w' := by
  revert w w'
  decide

end APFSib.TheStripSplitsACount
