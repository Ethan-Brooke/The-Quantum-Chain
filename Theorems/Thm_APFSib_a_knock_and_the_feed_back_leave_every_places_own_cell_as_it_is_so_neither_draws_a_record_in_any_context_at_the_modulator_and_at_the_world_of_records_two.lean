/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_a_knock_and_the_feed_back_leave_every_places_own_cell_as_it_is_so_neither_draws_a_record_in_any_context_at_the_modulator_and_at_the_world_of_records_two
title: In the world of marks, the feed-back of any place in any context, a knock in the modulator's context, and each of the two knocks of the world of record's context of two modulators leave every place's own cell as it is. A place's own cell drawn is its kept record (this seat's E-S2 reading), so none of these steps draws a record or takes one away
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 07:26 Pacific: "Yes it up" and "Tee", to this seat's question
 "Do you want that question teed up now instead of the wording?" (whether turning over a raw distinction costs a
 record). The builder's pass 271 (row 90) and its definitions of the feed-back, the knock and the two knocks.
 This seat's E-S2 Def, a kept record of a place of the marks half read as the place's own cell drawn.
status: Theorems about the SUPPLIED world of marks with wires as its processes. No declared input is used.
statement: in words.
 1. In every context, the feed-back of any place into any cell off the list leaves every place's own cell as it is.
 2. In the modulator's context, a knock leaves the place's own cell as it is.
 3. In the world of record's context of two modulators, each of the two knocks leaves both places' own cells as
    they are.
 4. So, read with this seat's E-S2 reading, none of these steps draws a record or takes one away. What a knock
    turns is the cell inside the place's mark, off the list, and with it the side of a place whose own cell is
    not drawn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This is evidence for the tee-up
 on sentence 11 of B06; it rules nothing.
-/
import Theorems.Thm_APFMark_a_knock_from_nothing_turns_its_places_side_and_holds_the_side_of_no_place_so_a_wire_that_kept_only_the_sides_it_holds_would_let_a_knock_change_a_distinction_unbilled

set_option autoImplicit false
open LawsOfForm APFMark.Inside

namespace APFSib.KnockKeepsCells

/-- 1. The feed-back of any place, in any context, leaves every place's own cell as it is. -/
theorem the_feed_back_leaves_every_places_own_cell_as_it_is (g : Ctx) (i : Fin (g.dims.1 + 1))
    (j : Fin (g.dims.2 + 1)) (z : St g) : (runWire g.dims (feedBack g i j) z).1 = z.1 := by
  funext k
  simp [runWire, feedBack, drawCell]

/-- 2. In the modulator's context, a knock leaves the place's own cell as it is. -/
theorem a_knock_leaves_the_places_own_cell_as_it_is (z : St modulator) : (knockIn cellIn z).1 = z.1 := by
  funext i
  fin_cases i
  simp [knockIn, runWire, ringWireIn, feedBack, drawCell, Function.iterate_succ_apply']

/-- 3. In the world of record's context of two modulators, each knock leaves both places' own cells as they are. -/
theorem in_the_context_of_two_each_knock_leaves_both_places_own_cells_as_they_are (z : St twoModulators) :
    (knockFirst z).1 = z.1 ∧ (knockSecond z).1 = z.1 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [knockFirst, knockSecond, runWire, firstRingWire, secondRingWire, feedBack, drawCell,
      Function.iterate_succ_apply', twoModulators]

/-- The three together. -/
theorem the_feed_back_and_the_knocks_draw_no_record_and_take_none_away :
    (∀ (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) (z : St g),
      (runWire g.dims (feedBack g i j) z).1 = z.1) ∧
    (∀ z : St modulator, (knockIn cellIn z).1 = z.1) ∧
    (∀ z : St twoModulators, (knockFirst z).1 = z.1 ∧ (knockSecond z).1 = z.1) :=
  ⟨the_feed_back_leaves_every_places_own_cell_as_it_is, a_knock_leaves_the_places_own_cell_as_it_is,
    in_the_context_of_two_each_knock_leaves_both_places_own_cells_as_they_are⟩

end APFSib.KnockKeepsCells
