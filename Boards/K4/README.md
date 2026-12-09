# K4: two systems together (clauses 25 to 28)

K4's typed forms for two systems, and clause 27 with the tube form (W-04): row 492's carrying through any links, least flux, K with closure and every place alike giving the tube array, the hand of three tables reversed through links turned over, the checkerboard ruled out by clause 27, the four loop tables, the occupant's knock as a quarter turn at its place, and A2's price with holds and knocks priced (rows 490 to 505).

**Build this board alone:** `lake build Boards.K4.Board`. That builds its 24 entry modules and the 377 tree modules they import, and nothing else of the tree.

- `Board.lean`: imports the entry modules.
- `FILES.txt`: every module of the closure, with its path and sha256. Entry modules are marked.
- `Audit.lean` and `Audit.out`: the axioms of every theorem in the closure, by `#auditModules` (`Boards/Audit`).

## Axiom audit

```
modules: 377; theorems audited: 4363
7 on [Classical.choice, Quot.sound]
2840 on [Classical.choice, Quot.sound, propext]
26 on [Quot.sound]
450 on [Quot.sound, propext]
410 on [propext]
18 on [Classical.choice]
612 on []
outside the standard three: 0 []
```

Every theorem rests on propext, Classical.choice and Quot.sound, or on fewer. None uses sorryAx or any other axiom.

## Entry modules

- `Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold`
- `Theorems.Thm_APFOne_Sibs_flux_closure_for_any_quarter_turn_links_no_flux_leaves_a_unit_cube_so_a_tube_cannot_end_and_counts_only_across_the_third_axis_run_straight_along_it`
- `Theorems.Thm_APFOne_in_space_K_and_closure_make_straight_tubes_a_quarter_turn_about_one_keeps_every_tube_one_way_and_with_H_in_the_section_the_tubes_are_the_tube_form`
- `Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section`
- `Theorems.Thm_APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form`
- `Theorems.Thm_APFOne_of_the_six_quarter_turns_only_the_knock_and_its_reverse_go_with_keeping_one_headings_part_so_a_carrying_as_in_row_482_that_goes_with_it_goes_with_the_knock_up_to_the_hand`
- `Theorems.Thm_APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd`
- `Theorems.Thm_APFOne_the_occupants_knock_is_a_quarter_turn_at_its_place_so_a_word_with_it_runs_the_steps_after_it_through_links_turned_against_it_and_at_nought_links_it_gives_either_hand`
- `Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror`
- `Theorems.Thm_APFOne_the_word_made_unit_is_three_times_the_hand_times_i_so_a_real_map_carrying_the_words_one_cell_over_sends_i_to_minus_i_under_the_checkerboard_and_to_i_under_the_tube_form`
- `Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not`
- `Theorems.Thm_APFOne_under_every_place_alike_every_place_is_a_corner_of_the_same_number_of_loop_squares_so_with_the_target_A2s_least_price_is_a_quarter_met_just_where_K_holds`
- `Theorems.Thm_APFOne_with_holds_and_knocks_priced_A2s_least_price_for_each_place_is_a_quarter_met_only_with_no_hold_no_knock_and_K_so_the_tube_array_is_the_least`
- `Theorems.Thm_APFPaper5_K4_completeness_from_composition`
- `Theorems.Thm_APFPaper5_K4_composite_only_reading`
- `Theorems.Thm_APFPaper5_K4_flipped_part`
- `Theorems.Thm_APFPaper5_K4_mirror_sheet`
- `Theorems.Thm_APFPaper5_K4_one_shared_quarter_turn_from_one_number_after_both_gain_a_side`
- `Theorems.Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state`
- `Theorems.Thm_APFPaper5_K4_record_book_linear`
- `Theorems.Thm_APFPaper5_K4_two_numbers_with_no_shared_turn_meet_all_but_the_first_order_clause`
- `Theorems.Thm_APFPaper5_K4_two_sheets`
- `Theorems.Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5`
- `Theorems.Thm_APFSib_a_word_cannot_see_a_half_turn_through_every_square_or_a_checkerboard_of_opposite_quarter_turns_and_where_twice_the_links_are_such_a_pattern_every_effect_is_real`

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings. Nothing here is derived from the six inputs. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
