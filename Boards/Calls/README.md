# The calls · What the chain stands on

Every proof in this repository is complete, but the chain's **ends** rest on premises. Some are inputs. The rest are the author's rulings and readings, each recorded with its time and its words. This page lists the ones that stand behind the chain's ends of record now, grouped by what they are about, and records which have left. An item leaves when a theorem under the same end supplies it, when it is a repeat of another item, or when no file under the ends uses it.

> **Status.** At the builder's BASIS version 54 (11 December 2026), **12 inputs and the calculus** stand behind the ends, read as one list (record 148). Four are sentences of FOUNDATION_INPUTS (revision 2026-12-09.1): B01, B06 and two of the basement's; the other 8 are the author's calls, readings and records. The calculus, Laws of Form, is shown and not counted. One condition is open: record 108, whether the world closes on itself, at the grid's end. None of the 8 is derived from the six inputs, which are FOUNDATION_INPUTS' six commitments: B01, B02, B04, B06, B07a and B07b. Two of the six, B01 and B06, are on the list. Three ends (one tally, K3, the grid) are also proved on the original occupant, with B01's premise proved and the record premise exactly D-OM (rows 538, 540). Call 1 left at BASIS 54 by theorem (record 178, row 881): a pair of marks tells a held ring's four states apart exactly when it takes one of marks 2 and 3 and one of marks 6 and 7, so the ways' reading by marks 3 and 7 is forced up to crossing; what remains, reading a ring by what tells its held states apart, is call 8's own clause.

## The chain on this page

```mermaid
flowchart TD
    G1["<b>Inputs</b> · 4<br/>B01; B06; oriented multiplicity, said of records;<br/>a kept record is a mark that stays drawn<br/>(FOUNDATION_INPUTS 2026-12-09.1)"]
    G2["<b>A reading of an input</b> · 1<br/>call 7: records tell profiles apart"]
    G3["<b>The occupant</b> · 2<br/>call 8 (record 141), with call 28 under it (record 171)<br/>and call 1 by theorem (row 881); record 107"]
    G4["<b>Sum</b> · 1<br/>call 30 as J3 (record 143): both sides<br/>survive, in unequal amounts"]
    G5["<b>Space</b> · 1<br/>walking back is a map of the calculus<br/>that changes something"]
    G6["<b>K2's readout</b> · 3<br/>record 144; record 168 (record 144 of any two rings);<br/>record 165"]
    CALC["<b>The calculus</b><br/>Laws of Form: shown, not counted"]
    subgraph ENDS["The chain's ends of record"]
        E1["one drawing, the members' sum, K3's end at a place<br/>and the field: families with no member repeated (row 814)"]
        E2["the grid, without ruling A (row 877)"]
        E3["the circle, the knock respected and<br/>walking back the mirror (row 880)"]
        E4["K2's readout on n rings (rows 745 to 752)"]
    end
    OPEN108["<b>Record 108</b><br/>whether the world closes on itself:<br/>open, at the grid's end"]
    G1 --> ENDS
    G2 --> ENDS
    G3 --> ENDS
    G4 --> ENDS
    G5 --> ENDS
    G6 --> ENDS
    CALC --> ENDS
    OPEN108 -.- E2

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef inputs fill:#eadcf8,stroke:#6a3fa0,stroke-width:2px,color:#24123a;
    class E1,E2,E3,E4 onrulings;
    class G2,G3,G4,G5,G6 rulings;
    class G1,CALC inputs;
    class OPEN108 open;
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean<br/>(none on this page)"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
        k6["The inputs: FOUNDATION_INPUTS"]:::inputs
    end
    KEY ~~~ G1
```

The four ends of row 814 are asked of families with no member repeated; with every family in scope they are the earlier ends of rows 562 and 528, and none of them needs call 24. The grid's end (row 877) holds without ruling A: the rule at each place is named by no other premise and not in the conclusion, so its premise does no work. The circle's end (row 880) needs only respect for the common knock (each crossing keeps sizes under the knock), with walking back the mirror and a walking back that changes something. Record 177 counts that respect under B01 and call 7; the Lean statement still takes it as a premise, so it is not derived. Row 550's end follows from row 880 and stays in the tree. K2's end of record is the readout on n rings (rows 745 to 752), in row 559's place (record 166): the closed readout quotient has kernel nought, the readout algebra is every complex map and its adjoint is walking back; its clauses 7, 9, 10 and 11 are proved on n rings, and under record 144 the ring knocks and heading turns generate every complex map.

**Parked:** in FOUNDATION_INPUTS and used by no end: B02, B04, B07a, B07b, record 122 part 2, call 26, and the basement's ruling A.

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. No box on this page is green. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |
| 🟪 | purple | **The inputs** (FOUNDATION_INPUTS): its six commitments, B01, B02, B04, B06, B07a and B07b, and its basement. Nothing in the chain is derived from the six yet. |

The same colours mean the same thing on every page.

## How the count has moved

From BASIS 32 the count is made by the builder's count tool, by clauses, and inputs are counted apart from calls. From BASIS 40 the basement is unbundled: each of its sentences is counted, and the calculus is shown and not counted. From BASIS 41 calls and inputs are one list (record 148), and a reading removes an item only by theorem (record 147).

| Date | Version | Behind the ends | What left |
|---|---|---|---|
| 8 Dec, morning | BASIS 28 | 39 | |
| 8 Dec | BASIS 29 | 38 | call 11: call 3 applies to a way wherever it is counted (record 139) |
| 8 Dec | BASIS 30 | 36 | 19 Nov 05:56 and ruling B of 14 Nov: their premises are supplied by theorems under the same ends |
| 8 Dec | BASIS 31 | 33 | call 16, 20 Nov 13:52, 18 Nov 15:39: unused under the ends, or repeats of calls 4 and 5 |
| 9 Dec | BASIS 32 | 27 calls, 3 inputs | row 519: the ends at one tally and one number need no counts, under oriented multiplicity said of records |
| 9 Dec | BASIS 33 | 18 calls, 3 inputs | rows 520 to 523: the number at a place read as two Gaussian numbers |
| 9 Dec | BASIS 34 | 12 calls, 3 inputs | row 524: the ends restated under the sentence, now in the basement (FOUNDATION_INPUTS 2026-12-09.1) |
| 9 Dec | BASIS 35 | 9 calls, 3 inputs | record 140, rows 525 to 530: call 1 (a held ring's four held states are told apart by exactly two marks, so under call 8 as restated it is a theorem); call 5 (the grid's end said of the places reached); record 106 (call 30 read as some link carrying three held ways; no end uses "room") |
| 9 Dec | BASIS 36 | 8 calls, 3 inputs | record 141: call 28; call 8's reading said of links |
| 9 Dec | BASIS 37 | 8 calls, 3 inputs | record 142: K2's end in the scope of 16 Nov 19:24 (row 532); the circle's working mix named (row 533) |
| 9 Dec | BASIS 38 | 7 calls, 3 inputs | record 143: call 22 (a run's number is its links' product, from "a crossing keeps the knock") and call 19 ("held", read of realized records: a ring whose outputs keep their records at rest settles held, and the clock keeps none) leave; "walking back is a map of the calculus that changes something" comes in; J3 restated: some link carries ways both of whose sides survive, in unequal amounts |
| 9 Dec | BASIS 39 | 6 calls, 3 inputs | record 145: a hold is the occupant's moments of re-entry superposed, so 16 Nov 19:24 leaves; K2's end is row 559 |
| 9 Dec | BASIS 40 | 12 calls, 6 inputs and the calculus | records 146 and 147: the basement unbundled, each sentence counted. Record 122 part 2 is used by no end and is parked |
| 9 Dec | BASIS 41 | 17 inputs and the calculus | record 148: one list. 19 Nov 09:43 leaves by row 560 |
| 9 Dec | BASIS 42 | 16 inputs and the calculus | row 561: call 26 follows from call 8 and record 107. It stays in FOUNDATION_INPUTS, parked |
| 9 Dec | BASIS 43 | 16 inputs and the calculus | record 149: the ends at one tally and K3 in the installed sentence's own scope (row 562). Nothing leaves |
| 9 Dec | BASIS 44 | 17 inputs and the calculus | 19 Nov 09:43 comes back: the Auditor did not second row 560's use in the count (Auditor 029). Row 560 stands as a theorem |
| 11 Dec | BASIS 45 | 19 inputs and the calculus | record 166: K2's end of record is the readout on n rings (rows 745 to 752), in row 559's place. Record 145 leaves; records 144, 153 and 165 come in |
| 11 Dec | BASIS 46 | 20 inputs and the calculus | record 168 comes in: record 144 read of any two rings |
| 11 Dec | BASIS 47 | 19 inputs and the calculus | record 153 leaves: the tree's phase record is a supplied predicate, and record 153 does not state its converse (the Auditor, with Sib's second) |
| 11 Dec | BASIS 48 | 18 inputs and the calculus | call 29 leaves (record 170) |
| 11 Dec | BASIS 49 | 17 inputs and the calculus | 19 Nov 09:43 leaves: a family's tally is the drawing of its ways listed side by side (rows 808, 809) |
| 11 Dec | BASIS 50 | 16 inputs and the calculus | call 28 is counted under call 8 (record 171): a universal sentence counts once |
| 11 Dec | BASIS 51 | 15 inputs and the calculus | call 24 leaves: the four ends on families with no member repeated (row 814) |
| 11 Dec | BASIS 52 | 14 inputs and the calculus | ruling A leaves: the grid's end holds without it (row 877) |
| 11 Dec | BASIS 53 | 13 inputs and the calculus | a crossing keeps the knock (record 143's premise) leaves: the circle's end needs only respect for the common knock, counted under B01 and call 7 (record 177, row 880) |
| 11 Dec | BASIS 54 | **12 inputs and the calculus** | call 1 leaves by theorem (record 178, row 881): a pair of marks tells a held ring's four states apart exactly when it takes one of marks 2 and 3 and one of marks 6 and 7, each reading marks 3 and 7 up to crossing |

An item that leaves is not withdrawn. It stays of record as the author's ruling; it is only no longer *behind the ends*.

## Worlds and need (row 530)

Shown for the ends as they stood at BASIS 35. Every end with hypotheses has a world meeting them all: the ends at one tally and at a place, the grid on the places reached, the field, and the circle. At the ends at one tally and at a place, both premises are needed, the sentence and B01. At the grid, the sentence at runs is needed: without it, a world whose places also carry a run's length counted in threes meets every other premise, and its places reached are not the grid. Not yet typed in their any-rings forms: the need of B01 and ruling A at the grid, of the held premise at the field, and of the circle's premises.

## The rule for counting

A ruling named in a note of a file under the ends is counted when it gives the meaning of a definition the ends use, or when it grounds a premise an end leaves open. It is not counted when the premise it grounded is supplied by a theorem under the same end (record 125). `FILES.txt` in this folder lists the 260 files under the ends. That list is the set searched.

## The ends

At BASIS 54 the ends of record are:
- row 814: one drawing, the members' sum, K3's end at a place and the field, on families with no member repeated;
- row 877: the grid on the places reached, without ruling A;
- row 880, statement 4: the circle;
- rows 745 to 752: K2's readout on n rings, with its clauses.

All are imported by this board's `Board.lean`. With them are the forms they stand beside:
- rows 562, 528, 561, 529 and 550, the ends of BASIS 44;
- row 559 (K2 under record 145) and row 532 (K2 in the scope of 16 November 19:24);
- row 530, worlds and need;
- rows 538 and 540, three ends on the original occupant;
- row 541, the circle on loops and a change of frame;
- row 542, a family is its members superposed;
- row 881, call 1 by theorem: what tells a held ring's states apart is marks 3 and 7, up to crossing.

Older forms of the ends stay on [the K3 chain](../K3Chain).

**What this page does not claim:** that any of the 8 calls, readings and records follows from the six inputs, or that the count cannot change. Respect for the common knock at the circle is counted under B01 and call 7 by the author's ruling; it is not derived. On the original occupant the record premise is exactly D-OM on the family map (rows 538, 540); where it has been tested since is in the builder's ledger.

## Axiom audit

```
modules: 260; theorems audited: 1962
7 on [Classical.choice, Quot.sound]
1221 on [Classical.choice, Quot.sound, propext]
25 on [Quot.sound]
170 on [Quot.sound, propext]
212 on [propext]
16 on [Classical.choice]
311 on []
outside the standard three: 0 []
```

Every theorem rests on propext, Classical.choice and Quot.sound, or on fewer. None uses sorryAx or any other axiom.

## Entry modules

- `Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two`
- `Theorems.Thm_APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled`
- `Theorems.Thm_APFPaper5_K2_under_record_122_in_the_scope_of_16_November_19_24_the_knock_is_a_hold_that_turns_nothing_drawn_it_comes_back_in_four_and_three_knocks_undo_it`
- `Theorems.Thm_APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it`
- `Theorems.Thm_APFOccupant_worlds_for_the_ends_of_basis_35_and_the_need_of_B01_and_the_sentence_at_the_ends_at_one_tally_and_at_a_place_and_of_the_sentence_at_runs_at_the_grid`
- `Theorems.Thm_APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map`
- `Theorems.Thm_APFOccupant_K3s_end_at_a_place_and_the_grids_end_on_the_original_occupant_their_B01_premise_proved_their_record_premise_D_OM_on_families_and_on_runs`
- `Theorems.Thm_APFOccupant_a_family_is_its_members_superposed_one_number_per_ring_what_its_number_fixes_agrees_on_one_tally_and_the_two_families_superposed_are_one_state_mixed_two`
- `Theorems.Thm_APFOccupant_against_gauge_and_quantum_form_a_loops_number_is_unchanged_by_a_change_of_frame_the_circle_holds_on_loops_and_tallies_read_ring_by_ring_miss_what_rings_share`
- `Theorems.Thm_APFPaper5_K2_under_record_145_a_hold_is_the_knocks_moments_superposed_left_as_it_is_by_its_step_each_mark_beside_its_reverse_so_it_keeps_no_record_and_19_24_follows`
- `Theorems.Thm_APFOccupant_every_ring_at_a_place_is_held_follows_from_a_context_is_held_rings_and_a_place_is_the_family_of_contexts_at_a_point_the_fields_end_without_call_26`
- `Theorems.Thm_APFOccupant_the_ends_at_one_tally_and_at_K3_in_the_installed_sentences_own_scope_families_that_keep_no_record_of_their_members`
- `Theorems.Thm_APFSib_the_four_ends_on_families_with_no_member_repeated_the_number_sum_one_drawing_K3_at_a_place_and_the_fields_end_so_call_24_is_not_reached`
- `Theorems.Thm_APFSib_the_grids_end_holds_without_ruling_A_the_rule_at_each_place_is_named_by_no_other_premise_and_not_in_the_conclusion_so_its_premise_does_no_work`
- `Theorems.Thm_APFSib_the_circles_end_needs_only_respect_for_the_common_knock_when_walking_back_is_the_mirror_and_the_sense_or_a_walking_back_that_changes_something_must_stay`
- `Theorems.Thm_APFSib_K2_clause_10_derived_on_the_occupant_the_readout_algebra_is_spanned_by_runs_of_its_own_moves_and_every_reading_of_every_effect_is_a_record`
- `Theorems.Thm_APFSib_K2_clause_10_under_record_153_every_states_reading_of_every_effect_is_a_record_of_the_number_and_numbers_records_read_alike_give_every_reading_alike`
- `Theorems.Thm_APFSib_K2_clause_11_on_n_rings_states_determine_the_order_an_effect_every_state_reads_between_nought_and_its_size_lies_between_nought_and_the_unit_and_measurements_are_sound`
- `Theorems.Thm_APFSib_K2_clause_7_on_n_rings_two_runs_are_told_apart_by_a_completed_context_exactly_when_they_differ_by_more_than_a_common_phase_and_states_alone_do_not_separate`
- `Theorems.Thm_APFSib_K2_clause_9_on_n_rings_the_unit_is_the_certain_effect_every_state_at_a_number_of_size_one_reads_it_as_one_and_it_is_the_only_self_adjoint_effect_read_as_every_states_size`
- `Theorems.Thm_APFSib_K2_readout_end_on_n_rings_the_closed_readout_quotient_has_kernel_nought_the_readout_algebra_is_every_complex_map_and_its_adjoint_is_walking_back`
- `Theorems.Thm_APFSib_K2_readout_on_n_rings_the_adjoint_of_a_runs_matrix_is_its_walk_back_the_two_ended_scores_are_phase_blind_context_and_adjoint_saturated_and_separate_so_the_null_space_is_nought`
- `Theorems.Thm_APFSib_under_record_144_the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice_so_the_ring_knocks_and_heading_turns_generate_every_complex_map`
- `Theorems.Thm_APFOccupant_a_pair_of_marks_tells_a_held_rings_four_states_apart_exactly_when_it_takes_one_of_marks_2_and_3_and_one_of_marks_6_and_7_so_its_ways_are_forced_up_to_crossing`

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings. Nothing here is derived from the six inputs. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
