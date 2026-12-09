# K4 · Two systems together (clauses 25 to 28)

K4 asks that two systems join into one, each keeping its own complex unit. Its clause 27 says more: both embeddings must send $i$ to **the same** quarter turn. In the one world of record, this becomes a question about the lattice gauge field the world's steps run through. Which arrangement of plaquette fluxes lets every place see a complex unit, at the least cost, with the same $i$ everywhere? The answer typed here is the **tube form**: a quarter flux quantum through one plaquette of every $2\times2$ cell, the same at every height.

> **Status.** Every theorem below is proved in Lean on the standard axioms. The route to the tube form rests on the author's records 134 to 136 and 138 and on calls 49 to 53. They concern the carrying of a way, the target at a place, every place alike, A2's price of one record per loop, and that capacity saturation is A1. On those rulings the tube form (W-04) is derived rather than supplied. Nothing here is derived from the six inputs. For an arbitrary fragment, K4 and the gluing theorem are not typed.

## The chain on this page

```mermaid
flowchart TD
    R492["<b>Row 492 · the walk through any links</b><br/>a discrete-time quantum walk on ℤ³<br/>in a ℤ₄ lattice gauge field"]
    R493["<b>Row 493 · least flux</b><br/>on period-two patterns, every mixed<br/>pattern costs at least one odd plaquette"]
    R495["<b>Rows 495–496 · K in the plane and in space</b><br/>A2's cheapest flux with the unit everywhere"]
    R500["<b>Row 500 · the tube array</b><br/>K, closure, homogeneity and one odd plaquette:<br/>straight flux tubes, one chirality or the checkerboard"]
    R497["<b>Row 497 · the hand</b><br/>h = Im tr(ABC), a Bargmann invariant,<br/>reverses when every link is conjugated"]
    R499["<b>Row 499 · clause 27</b><br/>the checkerboard sends i to −i one cell over:<br/>ruled out"]
    R501["<b>Row 501 · four loop tables</b><br/>a place sees the unit exactly where<br/>the plaquette flux beside it is odd"]
    R503["<b>Row 503 · the occupant's knock</b><br/>a local gauge rotation by i at one site"]
    R504["<b>Row 504 · the least price</b><br/>¼ record per site, met exactly by<br/>K with no hold and no knock"]
    TF["<b>The tube form (W-04)</b><br/>derived on records 134–138"]
    CK["<b>Clock words</b> (Sib 273, not yet in this repository)<br/>the axes taken in turn see the same unit"]

    R492 --> R493 --> R495 --> R500
    R492 --> R497 --> R499
    R492 --> R501
    R492 --> R503
    R501 --> R504
    R503 --> R504
    R500 --> R504 --> TF
    R499 --> TF
    R501 -.-> CK

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef target fill:#ffffff,stroke:#666,stroke-width:2px,stroke-dasharray:5 4,color:#222;
    classDef inputs fill:#eadcf8,stroke:#6a3fa0,stroke-width:2px,color:#24123a;
    class R492,R493,R497,R501,R503 proved;
    class R495,R500,R499,R504,TF onrulings;
    class CK proved;
    style CK stroke-dasharray:5 4
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
        k6["The six inputs"]:::inputs
    end
    KEY ~~~ R492
```

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |
| 🟪 | purple | **The six inputs** (FOUNDATION_INPUTS). Nothing in the chain is derived from them yet. |

The same colours mean the same thing on every page. A dashed green box is proved but not yet in this repository.

## The setting

> **The walk through any links** (row 492, written with the standard names)
>
> ```math
> \psi_{t+1}(p) \;=\; \begin{pmatrix} U_k(p-\hat e_k)\,\big(a+ib\big)(p-\hat e_k) \\[2pt] U_k(p)^{-1}\,\big(a-ib\big)(p+\hat e_k) \end{pmatrix},
> \qquad U_k(p) = i^{\,L_k(p)}
> ```
>
> where
> - $p\in\mathbb Z^3$ is a site, and $\hat e_k$ is the unit step along axis $k\in\{0,1,2\}$;
> - $\psi(p)=\big(a(p),\,b(p)\big)\in\mathbb C^2$ is the field at $p$, with $a$ the part moving *with* the axis and $b$ the part moving *against* it;
> - $L_k(p)\in\mathbb Z_4$ is the link from $p$ to $p+\hat e_k$, and $U_k(p)=i^{L_k(p)}$ is its parallel transport, a $\mathbb Z_4$ lattice gauge field;
> - one **tick** along $k$ applies the coin $\big(a,b\big)\mapsto\big(a+ib,\;a-ib\big)$, then shifts $a$ forward and $b$ back through the links.
>
> **Physically,** this is a coined discrete-time quantum walk in a background gauge field. The coin is $\sqrt2$ times a unitary. The **plaquette flux**, the lattice curl of the links,
>
> ```math
> \varphi_{xy}(c) \;=\; L_0(c) + L_1(c+\hat e_0) - L_0(c+\hat e_1) - L_1(c) \pmod 4,
> ```
>
> is the Wilson loop $i^{\varphi}$ round the square with lower corner $c$. It is the one thing a closed walk can feel. Turning every link by a site-dependent rotation, a gauge transformation, changes no closed loop.

## Theorem cards

### 1 · The hand is a Bargmann invariant, and conjugating the links reverses it

> ```math
> h(A,B,C) \;=\; \operatorname{Im}\,\operatorname{tr}(ABC),
> \qquad
> h_{-L}\big(T_1,T_2,T_3\big) \;=\; -\,h_{L}\big(T_1,T_2,T_3\big)
> ```
>
> where
> - $T=\overline{r}\,r^{\mathsf T}$ is a place's **table** for a word of ticks, read at a site $q$ on one side. Here $r=(r_1,r_2)\in\mathbb C^2$ are the reads from a unit input held in the $a$ slot and in the $b$ slot at $p$;
> - each table has rank one, so $\operatorname{tr}(T_1T_2T_3)=\langle r_1,r_2\rangle\langle r_2,r_3\rangle\langle r_3,r_1\rangle$ up to normalisation and complex conjugation: the **Bargmann invariant** of three rays, whose phase is a geometric (Pancharatnam) phase;
> - $-L$ is the link field with every link reversed, $U_k\mapsto\overline{U_k}$.

**The physics.** Reversing every link is complex conjugation of the dynamics. It swaps $i$ and $-i$. A real number cannot tell the two apart, but the imaginary part of a three-point invariant can, and it flips sign. So the hand is the observable that says which complex structure a place is using. Clause 27 needs exactly this: two systems joined must agree on their $i$.

**The math, step by step** (row 497, statements 1 to 3):
1. A mirrored field ticks like the field through the conjugate links, a quarter turn back.
2. So every read is a unit complex number times the conjugate of the read through $-L$, and every table is the conjugate of its partner.
3. $\operatorname{tr}(\overline{A}\,\overline{B}\,\overline{C})=\overline{\operatorname{tr}(ABC)}$, so the imaginary part changes sign.

**In Lean:** `APFOne.TheHandOfAPlace.through_the_links_turned_over_every_hand_of_three_tables_is_reversed`, and `a_unitary_table_on_both_sides_leaves_the_hand` (a unitary change of basis leaves $h$).

### 2 · A place sees its complex unit exactly where the plaquette flux beside it is odd

> ```math
> h\big(T_{\varnothing},\,T_{\hat e_0},\,T^{E}_{\circlearrowleft}\big)(p) \;=\; -2\,\operatorname{Im}\, i^{\,\Phi_E(p)},
> \qquad
> \Phi_E(p) \;=\; \varphi_{xy}(p) + \varphi_{xy}(p-\hat e_1)
> ```
>
> where
> - $T_\varnothing$ is the table of the empty word at $p$, the reference $\mathrm{diag}(1,0)$;
> - $T_{\hat e_0}$ is one tick along axis 0, read one step ahead;
> - $T^{E}_{\circlearrowleft}$ is the **loop table**: the word $y,x,y,x$ run from $p$ and read back at $p$;
> - $\Phi_E(p)$ is the total flux through the two plaquettes on the east side of $p$. The west, south and north loop tables read $\Phi_W,\Phi_S,\Phi_N$ in the same way.

**The physics.** A loop word splits the walker into two paths that meet again at $p$. They enclose two plaquettes, and their interference carries the Aharonov–Bohm phase $i^{\Phi}$. If $\Phi$ is $0$ or $2$, a phase of $\pm1$, everything the place reads stays real and the hand vanishes: no complex structure is visible. Only an odd flux, a quarter flux quantum $\pm\pi/2$, makes the reads genuinely complex.

**The math, step by step** (row 501):
1. A tick sends a link phase $i^{L}$ along with the walker, and $i^{m}i^{n}=i^{m+n}$.
2. At the origin, each loop table's two reads are sums of two unit phases: $i^{\varphi(c)}$ for one plaquette and $i^{-\varphi(c')}$ for its neighbour.
3. Against $T_\varnothing$ and $T_{\hat e_0}$, a table's hand is the real part of its off-diagonal entry (row 497, statement 5). That entry is $\pm2\operatorname{Im} i^{\Phi}$.
4. $\operatorname{Im} i^{\Phi}=0$ exactly when $\Phi\in\{0,2\}$. Moving the place (row 497, statement 6) gives the same result at every site.

**In Lean:** `APFOne.TheHandOfAPlace.the_east_loop_table_reads_the_flux_east_of_the_place` and `a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd`.

### 3 · The least price gives the tube form

> ```math
> \pi(p) \;\ge\; \tfrac14 \quad\text{for every site } p,
> \qquad
> \pi \equiv \tfrac14 \;\iff\; K \text{ holds, with no standing hold and no knock}
> ```
>
> ```math
> \text{tube form:}\qquad
> L_1(x,y,z) = \Big\lfloor \tfrac{x+1}{2} \Big\rfloor \bmod 4 \;\;(y \text{ even}),\qquad L_1 = 0 \;\;(y \text{ odd}),\qquad L_0 = L_2 = 0
> ```
>
> where
> - $\pi(p)$ is A2's **price** at a site: each odd plaquette costs one record, shared by its four corners. A standing hold or a knock at $p$ costs at least as much (record 135, call 53 (a));
> - $K$ is the flux pattern of rows 495 and 496: A2's cheapest, with the unit seen at every site;
> - in the tube form, $\varphi_{xy}=1$ exactly on the plaquettes whose lower corner has $x$ and $y$ both even. That is one quarter flux quantum in every $2\times2$ cell, threading straight tubes along axis 2.

**The physics.** Every site must see a complex unit (card 2), so every site needs an odd flux beside it. Flux costs records. The cheapest way to put an odd plaquette beside every site is one per $2\times2$ cell, and with homogeneity and closure in space the plaquettes line up into straight flux tubes. Homogeneity still allows two arrangements: one chirality for the whole world, or a checkerboard of opposite chiralities. Card 1 separates them. Under the checkerboard, a neighbouring cell reads $-i$ where this one reads $i$, so clause 27 fails. The tube form is left.

**In Lean:**
- `APFOne.TubesInSpace.in_space_every_place_alike_closure_the_unit_at_every_place_by_loops_holds_or_knocks_and_A2s_least_price_give_no_hold_no_knock_K_and_the_tube_array` (row 504);
- `one_hand_for_the_world_or_the_checkerboard` (row 500);
- row 499, `the_word_made_unit_is_three_times_the_hand_times_i…`, for clause 27 under the checkerboard.

**What this card does not claim:** that the rulings it rests on follow from the six inputs, or that K4 holds for an arbitrary fragment.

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
