# K1 and K2 · The score and the readout algebra

**K1** asks for a score on pairs of outcomes: a number for how a test and a preparation go together, which turns out to be an inner product. **K2** asks that the tests themselves form an algebra of observables, with words of tests taken modulo what no score can tell apart. Together they give the Hilbert-space metric and the algebra it acts on, before anything is complex. K3 supplies the complex structure.

> **Status.** K1's score and K2's quotient are proved in Lean for **any fragment**, with their hypotheses named. What K1's count *is* comes down to the author's records 110 to 112. Those force K1's table up to one sentence, "an output is party to no record but its own", which is neither ruled nor derived. K2's end rests on record 122. In the tube-form world, K1 and K2 are met and the readout is realised as matrices. Nothing here is derived from the six inputs.

## The chain on this page

```mermaid
flowchart TD
    K1S["<b>K1's score, any fragment</b><br/>the symmetric part of the ordered pairing<br/>is a real inner product; clause 2 named"]
    R110["<b>Records 110–112</b><br/>a count reads each way through K1's table<br/>on its two outputs, with signs; each output<br/>keeps a record of its own"]
    T386["<b>Rows 386–392</b><br/>the count is K1's score of an output with<br/>itself, times the overlap; with own records<br/>at one cost, the table is forced"]
    OWN["<b>An output is party to no record<br/>but its own</b><br/>not ruled, not derived (row 393)"]
    T416["<b>Rows 416–417 · the knock forced</b><br/>on Spencer-Brown's ring, the one held state<br/>the circuit reaches once its input is crossed;<br/>four steps settle every held state"]
    K2Q["<b>K2's quotient, any fragment</b><br/>closed words modulo a congruence<br/><i>clauses 4–6</i>"]
    RQ["<b>The readout quotient</b><br/>a null space kept by contexts and adjoints<br/>is a two-sided *-ideal; the quotient<br/>carries the adjoint and every score"]
    HYP["<b>Clauses 8, 11 and 12</b><br/>named hypotheses: separation, positivity,<br/>the state's extension"]
    ADJ["<b>The adjoint on the quotient,<br/>for any fragment</b><br/>that the null space is kept by adjoints"]
    CNT["<b>The counts' algebra as K2's<br/>readout quotient, any fragment</b>"]
    K2E["<b>Row 456 · K2's end</b><br/>the knock is a hold of order four:<br/>K⁴ = 1 and K³ = K⁻¹"]
    R122["<b>Record 122</b><br/>the knock is the occupant's own<br/>step of re-entry"]
    OW["<b>In the tube-form world</b><br/>K1 and K2 met; the readout<br/>realised as matrices"]

    K1S --> T386
    R110 --> T386
    T386 --> OWN
    T416 --> K2E
    R122 --> K2E
    K2Q --> RQ
    HYP -.-> K2Q
    ADJ -.-> RQ
    CNT -.-> K2Q
    K1S --> K2Q

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef inputs fill:#eadcf8,stroke:#6a3fa0,stroke-width:2px,color:#24123a;
    class K1S,K2Q,RQ,T416,OW proved;
    class T386,K2E onrulings;
    class R110,R122,HYP rulings;
    class OWN,ADJ,CNT open;
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
        k6["The six inputs"]:::inputs
    end
    KEY ~~~ K1S
```

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |
| 🟪 | purple | **The six inputs** (FOUNDATION_INPUTS). Nothing in the chain is derived from them yet. |

The same colours mean the same thing on every page.

## Theorem cards

### 1 · K1's score is a real inner product

> ```math
> g(x,y) = \tfrac12\big(C(\theta x,y) + C(\theta y,x)\big),\qquad
> \omega(x,y) = \tfrac12\big(C(\theta x,y) - C(\theta y,x)\big),\qquad
> C(\theta x,y) = g(x,y) + \omega(x,y)
> ```
>
> ```math
> g(x,x) = C(\theta x, x),\qquad \omega(x,x) = 0,\qquad
> g(x+y,x+y) + g(x-y,x-y) = 2g(x,x) + 2g(y,y)
> ```
>
> where
> - $V_P$ and $V_E$ are the real spaces of preparation classes (states) and test classes (effects);
> - $C: V_E\times V_P\to\mathbb R$ is the **ordered pairing**, the score of a test against a preparation, assumed real-bilinear (clause 2, named as `IsBilinear`);
> - $\theta: V_P\to V_E$ is a linear isomorphism, pairing each preparation with its own test;
> - $g$ is the **ledger form**, the symmetric part, and $\omega$ is the **orientation form**, the antisymmetric part.
>
> If the diagonal $C(\theta x,x)$ is non-negative and vanishes only at $x=0$, then $g$ is **positive definite**: a real inner product on states.

**The physics.** In quantum theory, the probability that a state passes a test comes from an inner product. Here that structure is read off the score. Its symmetric part is a metric, positive definite as soon as a state always passes its own test. Its antisymmetric part is the kind of term that becomes the imaginary part of a Hermitian inner product once the algebra is complex (K3). The parallelogram law is what makes $g$ come from a norm. Nothing here uses that $\theta$ is invertible, only that it is linear.

**In Lean:** `APFPaper5.K1.ledgerForm_symm`, `exchanged_eq_ledger_add_orientation`, `orientationForm_antisymm`, `diagonal_parallelogram`, `ledgerForm_posDef`. Status: conditional on the named hypotheses, proved for any fragment.

### 2 · The readout algebra is a quotient by the null ideal

> ```math
> \mathcal N = \{\, a \in \mathcal W \;:\; s(a) = 0 \text{ for every score } s \text{ in the family} \,\},
> \qquad
> \mathcal A = \mathcal W / \mathcal N
> ```
>
> where
> - $\mathcal W$ is the algebra of **words**: tests composed in sequence, with formal combinations;
> - a family of scores is **closed under contexts and adjoints**: if $s$ is in it, then $a\mapsto s(uav)$ for any words $u,v$, and $a\mapsto s(a^{*})$, are combinations of scores in it;
> - $\mathcal N$ is the **null space**: the combinations no score in the family can see;
> - $\mathcal A$ is the **readout algebra**: words up to everything no score tells apart.
>
> Then $\mathcal N$ is a two-sided ideal with $\mathcal N^{*}=\mathcal N$, so $\mathcal A$ is a $*$-algebra. The quotient map is onto with kernel $\mathcal N$, and every score that vanishes on $\mathcal N$ factors through $\mathcal A$ in exactly one way.

**The physics.** This is the operational equivalence of measurement sequences, and the same step as the null-ideal quotient in the GNS construction. Two procedures that no experiment can tell apart are the same observable. Because the family is closed under context ($uav$) and under the adjoint, the identification respects multiplication and the $*$, so what is left is an algebra of observables.

**In Lean:** `APFSib.ReadoutQuotient.the_score_null_space_of_a_context_and_adjoint_saturated_family_is_an_adjoint_stable_two_sided_ideal`, `the_quotient_by_an_adjoint_stable_two_sided_ideal_carries_the_adjoint`, `every_score_that_is_nought_on_the_ideal_factors_through_the_quotient_in_one_way`. **Not done (red):** that the null space of an arbitrary fragment is closed under adjoints. That is the hypothesis this card takes.

### 3 · K2's end: the knock is a hold of order four

> ```math
> K \in \mathrm{Hold},\qquad K^{4} = 1,\qquad K^{3} = K^{-1}
> ```
>
> where
> - $K$ is the **knock**: the occupant's own step of re-entry, Spencer-Brown's mark crossing back into itself (record 122);
> - a **hold** is a step that keeps every record: a symmetry of the readout, changing nothing any score sees;
> - in the tube-form world $K$ acts as multiplication by $i$ at every site.

**The physics.** A step that keeps every record and returns after four applications generates a $\mathbb Z_4$ symmetry of the readout, the four powers of $i$. On Spencer-Brown's ring it is forced as well (rows 416 and 417). With the input crossed, the knock's state is the one held state the circuit reaches, and four steps, no fewer, settle every held state. This order-four step is what K3 turns into a central $J$ with $J^2=-1$.

**In Lean:** `APFPaper5.K2.UnderRecord122.under_record_122_the_knock_is_a_hold_it_comes_back_in_four_and_three_knocks_undo_it`; `APFPaper5.K1.TheKnockForced.the_knock_crosses_the_input_is_held_and_four_or_more_steps_give_its_ring` and `three_steps_are_not_enough_from_any_held_state`.

**What this page does not claim:** that records 110 to 112 or 122 follow from the six inputs, or that K2's clauses 8, 11 and 12 hold for an arbitrary fragment.

## Axiom audit

```
modules: 485; theorems audited: 5076
7 on [Classical.choice, Quot.sound]
3341 on [Classical.choice, Quot.sound, propext]
42 on [Quot.sound]
469 on [Quot.sound, propext]
456 on [propext]
20 on [Classical.choice]
741 on []
outside the standard three: 0 []
```

Every theorem rests on propext, Classical.choice and Quot.sound, or on fewer. None uses sorryAx or any other axiom.

## Entry modules

- `Theorems.Thm_APFMark_in_the_world_of_marks_with_anything_inside_a_family_is_counted_just_when_its_distinctions_are_distinct_K1_holds_of_it_and_its_score_is_a_records_cost_on_the_diagonal_nought_off_it`
- `Theorems.Thm_APFMark_places_that_read_one_another_every_hold_step_of_K1_is_drawn_by_a_wire_the_quarter_turn_comes_round_in_four_on_every_row_and_Spencer_Browns_knock_is_a_crossing_and_four_steps_of_one_wire`
- `Theorems.Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles`
- `Theorems.Thm_APFPaper5_K1_a_hold_that_settles_moves_nothing_one_that_undoes_itself_is_back_in_two_steps_and_the_quarter_turn_is_two_such_that_do_not_commute`
- `Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses`
- `Theorems.Thm_APFPaper5_K1_a_two_sided_defender_turns_the_fact_over_and_on_four_states_one_that_loses_nothing_is_a_half_turn_or_a_quarter_turn`
- `Theorems.Thm_APFPaper5_K1_additive_nonneg_linear`
- `Theorems.Thm_APFPaper5_K1_alignment_count`
- `Theorems.Thm_APFPaper5_K1_bilinearization`
- `Theorems.Thm_APFPaper5_K1_bill_is_a_sum`
- `Theorems.Thm_APFPaper5_K1_bill_not_a_sum_world`
- `Theorems.Thm_APFPaper5_K1_counted_from_the_occupant_statement`
- `Theorems.Thm_APFPaper5_K1_counted_pair_under_the_occupant_statement`
- `Theorems.Thm_APFPaper5_K1_counted_pair_with_relation`
- `Theorems.Thm_APFPaper5_K1_every_side_pattern`
- `Theorems.Thm_APFPaper5_K1_hold_turns_one_over`
- `Theorems.Thm_APFPaper5_K1_identity_exchange`
- `Theorems.Thm_APFPaper5_K1_interface_bridge`
- `Theorems.Thm_APFPaper5_K1_joint_pair_two_tables`
- `Theorems.Thm_APFPaper5_K1_keeps_relations_iff_rearranged`
- `Theorems.Thm_APFPaper5_K1_ledger_party_score`
- `Theorems.Thm_APFPaper5_K1_list_reduced`
- `Theorems.Thm_APFPaper5_K1_mark_table`
- `Theorems.Thm_APFPaper5_K1_mark_table_instance`
- `Theorems.Thm_APFPaper5_K1_moves_iff_quarter_turn`
- `Theorems.Thm_APFPaper5_K1_moves_said_of_which_state`
- `Theorems.Thm_APFPaper5_K1_no_half_of_a_quarter_turn`
- `Theorems.Thm_APFPaper5_K1_occupant_history`
- `Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_a_tally_of_ways_holds_on_a_heading_at_least_the_sizes_of_its_two_differences_which_are_not_the_two_parts_of_its_number`
- `Theorems.Thm_APFPaper5_K1_on_Sibs_tallies_one_tally_of_each_number_holds_no_way_with_its_reverse_and_where_A2_realizes_the_cheapest_tally_that_does_a_job_it_holds_none_the_job_does_not_read`
- `Theorems.Thm_APFPaper5_K1_on_Spencer_Browns_ring_the_knock_is_the_one_held_state_the_circuit_reaches_once_its_input_is_crossed_and_it_takes_four_steps_from_every_held_state`
- `Theorems.Thm_APFPaper5_K1_on_source_data`
- `Theorems.Thm_APFPaper5_K1_oriented_count`
- `Theorems.Thm_APFPaper5_K1_own_record_family_identity_exchange`
- `Theorems.Thm_APFPaper5_K1_pair_parity`
- `Theorems.Thm_APFPaper5_K1_pair_table_symm`
- `Theorems.Thm_APFPaper5_K1_party_score`
- `Theorems.Thm_APFPaper5_K1_party_score_joint_pair`
- `Theorems.Thm_APFPaper5_K1_party_score_of_own_record`
- `Theorems.Thm_APFPaper5_K1_plane_K1`
- `Theorems.Thm_APFPaper5_K1_plane_cost_quadratic`
- `Theorems.Thm_APFPaper5_K1_pooled_counts`
- `Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over`
- `Theorems.Thm_APFPaper5_K1_quarter_turn_forced_on_two`
- `Theorems.Thm_APFPaper5_K1_rank_three`
- `Theorems.Thm_APFPaper5_K1_rearrangement`
- `Theorems.Thm_APFPaper5_K1_record_book_table`
- `Theorems.Thm_APFPaper5_K1_record_model_bridge`
- `Theorems.Thm_APFPaper5_K1_record_model_economy`
- `Theorems.Thm_APFPaper5_K1_record_tables_and_turns`
- `Theorems.Thm_APFPaper5_K1_records_meet_continuity_at_resolution`
- `Theorems.Thm_APFPaper5_K1_residue_world_counted`
- `Theorems.Thm_APFPaper5_K1_score_respects_classes`
- `Theorems.Thm_APFPaper5_K1_shared_cost`
- `Theorems.Thm_APFPaper5_K1_shared_cost_counting`
- `Theorems.Thm_APFPaper5_K1_shared_count`
- `Theorems.Thm_APFPaper5_K1_shared_count_card`
- `Theorems.Thm_APFPaper5_K1_source_counted_family`
- `Theorems.Thm_APFPaper5_K1_source_party_score_meets_K1`
- `Theorems.Thm_APFPaper5_K1_support_novel_of_own_record`
- `Theorems.Thm_APFPaper5_K1_table_kernel_and_support`
- `Theorems.Thm_APFPaper5_K1_the_assembly_of_pass_190_needs_the_hinge_of_one_distinction_only_and_the_weaker_reading_and_in_the_world_of_several_places_every_one_of_its_hypotheses_is_proved`
- `Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input`
- `Theorems.Thm_APFPaper5_K1_the_wave_without_end_from_the_forms_on_file_for_B06_and_one_hinge_and_what_holding_at_each_held_state_comes_to`
- `Theorems.Thm_APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one`
- `Theorems.Thm_APFPaper5_K1_three_directions`
- `Theorems.Thm_APFPaper5_K1_turn_on_a_pair`
- `Theorems.Thm_APFPaper5_K1_turn_round_meets_occupant_reading`
- `Theorems.Thm_APFPaper5_K1_turn_round_resolution`
- `Theorems.Thm_APFPaper5_K1_turn_structure`
- `Theorems.Thm_APFPaper5_K1_two_marks_minimum`
- `Theorems.Thm_APFPaper5_K1_under_record_106_a_context_with_room_for_N_held_ways_holds_exactly_the_differences_of_size_at_most_N_so_it_resolves_the_circle_only_so_finely`
- `Theorems.Thm_APFPaper5_K1_under_the_ruled_reading_the_wave_without_end_follows_from_the_forms_on_file_and_a_hinge_said_only_of_all_that_is_held`
- `Theorems.Thm_APFPaper5_K1_weighted_record_model`
- `Theorems.Thm_APFPaper5_K1_where_what_keeps_no_record_changes_nothing_recorded_to_hold_a_side_takes_a_record_exactly_when_some_perturbation_turns_it_over_and_the_wave_needs_only_that_and_a_protocol_that_puts_back`
- `Theorems.Thm_APFPaper5_K2_a_free_process_changes_nothing_recorded`
- `Theorems.Thm_APFPaper5_K2_a_hold_is_a_run_of_knocks_so_every_hold_rearranges_the_two_outputs_has_a_way_back_turns_both_over_in_two_and_keeps_a_table_exactly_where_it_treats_them_alike`
- `Theorems.Thm_APFPaper5_K2_a_protocol_that_changes_what_is_recorded_bills_the_floor`
- `Theorems.Thm_APFPaper5_K2_closed_boundary_on_words`
- `Theorems.Thm_APFPaper5_K2_hold_as_defined`
- `Theorems.Thm_APFPaper5_K2_hold_score`
- `Theorems.Thm_APFPaper5_K2_hold_words`
- `Theorems.Thm_APFPaper5_K2_hold_words_and_the_bound`
- `Theorems.Thm_APFPaper5_K2_holds_are_table_symmetries`
- `Theorems.Thm_APFPaper5_K2_holds_keep_table`
- `Theorems.Thm_APFPaper5_K2_holds_no_reading_sees_and_stricter_tests`
- `Theorems.Thm_APFPaper5_K2_holds_under_the_sentence`
- `Theorems.Thm_APFPaper5_K2_kept_class_cost`
- `Theorems.Thm_APFPaper5_K2_no_hold_on_the_recorded_side`
- `Theorems.Thm_APFPaper5_K2_quarter_turns_are_holds`
- `Theorems.Thm_APFPaper5_K2_recorded_classes`
- `Theorems.Thm_APFPaper5_K2_source_symmetries_give_holds`
- `Theorems.Thm_APFPaper5_K2_split_world`
- `Theorems.Thm_APFPaper5_K2_state_class_candidates`
- `Theorems.Thm_APFPaper5_K2_the_knock_rearranges_a_places_two_outputs_by_a_permutation_with_one_turned_over_keeps_the_table_that_treats_them_alike_and_comes_back_in_four_so_it_is_a_hold`
- `Theorems.Thm_APFPaper5_K2_the_three_closure_facts_derived`
- `Theorems.Thm_APFPaper5_K2_under_call_33_a_record_is_kept_over_a_stretch_a_mark_drawn_at_rest_keeps_one_through_the_rest_and_a_knock_that_turns_it_ends_it_while_the_mark_is_moved`
- `Theorems.Thm_APFPaper5_K2_under_record_122_the_knock_is_a_hold_the_occupants_own_step_of_re_entry_it_comes_back_in_four_and_three_knocks_undo_it`
- `Theorems.Thm_APFPaper5_K2_under_record_124_an_output_at_rest_keeps_a_record_exactly_when_it_is_drawn_and_knocked_on_keeps_none_so_call_16s_clause_on_records_follows_each_way_of_the_ruling_needed`
- `Theorems.Thm_APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold`
- `Theorems.Thm_APFSib_K1s_ruled_table_of_four_outputs_each_with_one_record_of_its_own_at_one_cost_is_nought_across_headings_with_one_number_so_the_hinges_two_assumed_conditions_hold_of_own_records`
- `Theorems.Thm_APFSib_K1s_score_carried_over_a_ways_number_is_forced_to_be_the_weight_and_adds_over_a_tests_outcomes_while_on_a_joint_K1_adds_where_the_weight_multiplies`
- `Theorems.Thm_APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint`
- `Theorems.Thm_APFSib_K2_clause_7_a_at_a_place_the_record_shares_of_sixteen_completed_contexts_tell_held_joints_apart_exactly_up_to_a_complex_multiple`
- `Theorems.Thm_APFSib_K2_clause_7_b_at_a_place_a_combination_of_words_is_record_null_exactly_when_its_matrix_is_nought_and_a_complex_multiple_of_a_held_joint_gives_the_same_state`
- `Theorems.Thm_APFSib_K2_clause_7b_under_the_tube_form_at_every_place_and_every_two_places_a_combination_of_the_worlds_own_words_is_record_null_exactly_when_its_matrix_is_nought`
- `Theorems.Thm_APFSib_K2_clause_8_at_a_place_the_two_ended_score_separates_every_map_the_one_ended_score_exactly_the_self_adjoint_ones_with_K4_and_K5_at_a_place`

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings. Nothing here is derived from the six inputs. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
