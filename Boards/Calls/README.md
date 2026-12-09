# The calls: the rulings, readings and inputs behind the chain

The chain's seven ends: the grid from records, K2's end under record 122, the family on the ring (the end at a place and the field's end), K3's end at a place with the sign as call 3 reads it, the circle on the chain, and the end at a place with call 3 read of either way (row 505). Their import closure is the set of files whose notes the count behind the chain is taken from: 33 rulings, readings and inputs at BASIS version 31 (8 December 2026).

**Build this board alone:** `lake build Boards.Calls.Board`. That builds its 6 entry modules and the 190 tree modules they import, and nothing else of the tree.

- `Board.lean`: imports the entry modules.
- `FILES.txt`: every module of the closure, with its path and sha256. Entry modules are marked.
- `Audit.lean` and `Audit.out`: the axioms of every theorem in the closure, by `#auditModules` (`Boards/Audit`).

## Axiom audit

```
modules: 190; theorems audited: 1501
7 on [Classical.choice, Quot.sound]
908 on [Classical.choice, Quot.sound, propext]
21 on [Quot.sound]
141 on [Quot.sound, propext]
143 on [propext]
16 on [Classical.choice]
265 on []
outside the standard three: 0 []
```

Every theorem rests on propext, Classical.choice and Quot.sound, or on fewer. None uses sorryAx or any other axiom.

## Entry modules

- `Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods`
- `Theorems.Thm_APFPaper5_K2_under_record_122_the_knock_is_a_hold_the_occupants_own_step_of_re_entry_it_comes_back_in_four_and_three_knocks_undo_it`
- `Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring`
- `Theorems.Thm_APFPaper5_K3_the_end_at_a_place_with_the_sign_as_call_3_reads_it_under_call_2s_setting_record_104_on_the_tally_is_a_theorem_of_that_setting_and_not_needed_beside_calls_2_and_3`
- `Theorems.Thm_APFPaper5_the_circle_on_the_chain_where_a_link_carries_three_held_ways_the_turns_runs_carry_come_near_every_point_of_the_circle_each_ruling_needed_and_all_met_together`
- `Theorems.Thm_APFSib_the_end_at_a_place_holds_with_call_3_read_of_either_way_of_a_count_and_no_hypothesis_that_the_common_knock_keeps_the_table_so_call_11_is_not_needed_at_the_ends`

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings. Nothing here is derived from the six inputs. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
