# The calls · What the chain stands on

Every proof in this repository is complete, but the chain's **ends** rest on premises. Some are inputs. The rest are the author's rulings and readings, each recorded with its time and its words. This page lists the ones that stand behind the chain's seven ends now, grouped by what they are about, and records which have left. An item leaves when a theorem under the same end supplies it, when it is a repeat of another item, or when no file under the ends uses it.

> **Status.** At the builder's BASIS version 38 (9 December 2026, record 143), **7** calls and readings and **3** inputs stand behind the seven ends, at two seats; by clauses, 15 in content. One condition is open: record 108, whether the world closes on itself, at the grid's end. None of the 7 is derived from the six inputs. Three ends (one tally, K3, the grid) are now also proved on the original occupant, with B01's premise proved and the record premise exactly D-OM (rows 538, 540).

## The chain on this page

```mermaid
flowchart TD
    G1["<b>Inputs</b> · 3<br/>B01, B06, the basement<br/>(FOUNDATION_INPUTS 2026-12-09.1)"]
    G2["<b>A reading of an input</b> · 1<br/>call 7"]
    G3["<b>The occupant</b> · 3<br/>16 Nov 19:24; call 8 (record 141);<br/>record 107"]
    G4["<b>Sum</b> · 1<br/>call 30 as J3 (record 143): both sides<br/>survive, in unequal amounts"]
    G5["<b>Space</b> · 2<br/>walking back is a map of the calculus<br/>that changes something; call 29 (the turn's name)"]
    subgraph ENDS["The chain's seven ends"]
        E1["one tally (row 528)"]
        E2["the number as the members' sum (row 528)"]
        E3["K3's end at a place (row 528)"]
        E4["the field (row 528)"]
        E5["the circle, crossings as maps of the calculus (row 550)"]
        E6["the grid, on the places the runs reach (row 529)"]
        E7["K2's end, in the scope of 16 Nov 19:24 (row 532)"]
    end
    OPEN108["<b>Record 108</b><br/>whether the world closes on itself:<br/>open, at the grid's end"]
    G1 --> ENDS
    G2 --> ENDS
    G3 --> ENDS
    G4 --> ENDS
    G5 --> ENDS
    OPEN108 -.- E6

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef inputs fill:#eadcf8,stroke:#6a3fa0,stroke-width:2px,color:#24123a;
    class E1,E2,E3,E4,E5,E6,E7 onrulings;
    class G2,G3,G4,G5 rulings;
    class G1 inputs;
    class OPEN108 open;
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
        k6["The six inputs"]:::inputs
    end
    KEY ~~~ G1
```

The ends of row 528 hold for contexts of **any number of held rings**. The grid's end says less than before: places no run reaches are not said to be on the grid. The circle's end (row 550) takes a run's number as its links' product and walking back as the mirror from two readings, not as rulings: a crossing keeps side-by-side drawing and the knock (ruling A said of links), and walking back is a map of the occupant's calculus that changes something. The basement carries, unchanged, Laws of Form, record 122 part 2, call 26, ruling A, oriented multiplicity said of records, and a kept record is a mark that stays drawn.

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |
| 🟪 | purple | **The six inputs** (FOUNDATION_INPUTS). Nothing in the chain is derived from them yet. |

The same colours mean the same thing on every page.

## How the count has moved

From BASIS 32 the count is made by the builder's count tool, by clauses, and inputs are counted apart from calls.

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
| 9 Dec | BASIS 38 | **7 calls, 3 inputs** | record 143: call 22 (a run's number is its links' product, from "a crossing keeps the knock") and call 19 ("held", read of realized records: a ring whose outputs keep their records at rest settles held, and the clock keeps none) leave; "walking back is a map of the calculus that changes something" comes in; J3 restated: some link carries ways both of whose sides survive, in unequal amounts |

An item that leaves is not withdrawn. It stays of record as the author's ruling; it is only no longer *behind the ends*.

## Worlds and need (row 530)

Every end with hypotheses has a world meeting them all: the ends at one tally and at a place, the grid on the places reached, the field, and the circle. At the ends at one tally and at a place, both premises are needed, the sentence and B01. At the grid, the sentence at runs is needed: without it, a world whose places also carry a run's length counted in threes meets every other premise, and its places reached are not the grid. Not yet typed in their any-rings forms: the need of B01 and ruling A at the grid, of the held premise at the field, and of the circle's premises.

## The rule for counting

A ruling named in a note of a file under the ends is counted when it gives the meaning of a definition the ends use, or when it grounds a premise an end leaves open. It is not counted when the premise it grounded is supplied by a theorem under the same end (record 125). `FILES.txt` in this folder lists the 228 files under the ends. That list is the set searched.

## The ends

All seven are imported by this board's `Board.lean`: row 528 (one tally, the members' sum, K3 and the field, for any number of held rings), row 529 (the grid on the places reached), row 532 (K2) and row 550 (the circle). With them: rows 538 and 540, three ends on the original occupant; row 541, the circle on loops and a change of frame; row 542, a family is its members superposed. The earlier forms of the ends stay on [the K3 chain](../K3Chain).

**What this page does not claim:** that any of the 7 follows from the six inputs, or that the count cannot change. Call 7 stays explicit; on the original occupant, the open item is D-OM on the family map. Whether naming the circle's quantity a "turn" counts (call 29) is the author's to rule; if not, the count is 6.

## Axiom audit

```
modules: 228; theorems audited: 1726
7 on [Classical.choice, Quot.sound]
1059 on [Classical.choice, Quot.sound, propext]
22 on [Quot.sound]
148 on [Quot.sound, propext]
190 on [propext]
16 on [Classical.choice]
284 on []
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

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings. Nothing here is derived from the six inputs. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
