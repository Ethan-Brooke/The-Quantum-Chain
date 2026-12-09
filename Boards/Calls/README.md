# The calls · What the chain stands on

Every proof in this repository is complete, but the chain's **ends** rest on premises. Some are inputs. Most are the author's rulings and readings, each recorded with its time and its words. This page lists the ones that stand behind the chain's seven ends now, grouped by what they are about, and records which have left. An item leaves when a theorem under the same end supplies it, when it is a repeat of another item, or when no file under the ends uses it.

> **Status.** At the builder's BASIS version 31 (8 December 2026), **33** rulings, readings and inputs stand behind the seven ends, at two seats. There are no definitional choices under the ends. One condition is open: record 108, whether the world closes on itself, at the grid's end. None of the 33 is derived from the six inputs.

## The chain on this page

```mermaid
flowchart TD
    G1["<b>Inputs</b> · 3<br/>B01, B06, the basement"]
    G2["<b>A reading of an input</b> · 1<br/>call 7"]
    G3["<b>The mark and the occupant</b> · 9<br/>record 122; 16 Nov 19:24; calls 1, 19, 26;<br/>ruling A; 19 Nov 05:17; calls 2 and 8"]
    G4["<b>Sum</b> · 9<br/>19 Nov 09:43; 20 Nov 13:10; 21 Nov 06:10;<br/>the 16 Nov picture; calls 3, 24, 25, 30;<br/>record 106"]
    G5["<b>Space</b> · 11<br/>19 Nov 07:30; 21 Nov ruling B and 08:14;<br/>record 107; calls 4, 5, 22, 23, 27, 28, 29"]
    subgraph ENDS["The chain's seven ends"]
        E1["the grid from records"]
        E2["K2's end: the knock is a hold"]
        E3["the end at a place, on the ring"]
        E4["the field's end, on the ring"]
        E5["K3's end at a place, the sign by call 3"]
        E6["the circle on the chain"]
        E7["the end at a place, either way (row 505)"]
    end
    OPEN108["<b>Record 108</b><br/>whether the world closes on itself:<br/>open, at the grid's end"]
    G1 --> ENDS
    G2 --> ENDS
    G3 --> ENDS
    G4 --> ENDS
    G5 --> ENDS
    OPEN108 -.- E1

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef inputs fill:#eadcf8,stroke:#6a3fa0,stroke-width:2px,color:#24123a;
    class E1,E2,E3,E4,E5,E6,E7 onrulings;
    class G1,G2,G3,G4,G5 rulings;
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

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |
| 🟪 | purple | **The six inputs** (FOUNDATION_INPUTS). Nothing in the chain is derived from them yet. |

The same colours mean the same thing on every page.

## How the count has moved

| Date | Version | Behind the ends | What left |
|---|---|---|---|
| 8 Dec, morning | BASIS 28 | 39 | |
| 8 Dec | BASIS 29 | 38 | call 11: call 3 applies to a way wherever it is counted (record 139) |
| 8 Dec | BASIS 30 | 36 | 19 Nov 05:56 and ruling B of 14 Nov: their premises are supplied by theorems under the same ends |
| 8 Dec | BASIS 31 | **33** | call 16, 20 Nov 13:52, 18 Nov 15:39: unused under the ends, or repeats of calls 4 and 5 |

An item that leaves is not withdrawn. It stays of record as the author's ruling; it is only no longer *behind the ends*.

## The rule for counting

A ruling named in a note of a file under the ends is counted when it gives the meaning of a definition the ends use, or when it grounds a premise an end leaves open. It is not counted when the premise it grounded is supplied by a theorem under the same end (record 125). `FILES.txt` in this folder lists the 190 files under the ends. That list is the set searched.

## The ends

The ends themselves are on the other pages: the grid, the circle and the end at a place on [the K3 chain](../K3Chain), and K2's end on [K1 and K2](../K1K2).

**What this page does not claim:** that any of the 33 follows from the six inputs, or that the count cannot change. Two items stand by their grounds alone and are being checked: call 23 and 21 November ruling B.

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
