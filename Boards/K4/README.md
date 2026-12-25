# K4 · Two systems together (clauses 25 to 28)

K4 asks that two systems join into one, each keeping its own complex unit. Its clause 27 says more: both embeddings must send $i$ to **the same** quarter turn. In the one world of record, this becomes a question about the lattice gauge field the world's steps run through. Which arrangement of plaquette fluxes lets every place see a complex unit, at the least cost, with the same $i$ everywhere? The answer typed here is the **tube form**: a quarter flux quantum through one plaquette of every $2\times2$ cell, the same at every height.

> **Status.** Every theorem below is proved in Lean on the standard axioms. The route to the tube form rests on the author's records 134 to 136 and 138 and on calls 49 to 53. They concern the carrying of a way, the target at a place, every place alike, A2's price of one record per loop, and that capacity saturation is A1. On those rulings the tube form (W-04) is derived rather than supplied. The rulings are taken as given and not derived. **At BASIS 64 (16 December 2026, release V1.5) K4 has an end of record:** the K4 end at a pair of places, stated on two whole Gaussian numbers per heading (row 2272, record 221). It stands on the inputs listed on [the Calls page](../Calls), and at that end the relay's law and the tick law are supplied model choices, shown there as open. The boxes and cards below are the route to the tube form as it stood on 8 December, and every theorem in them stays in the tree. **At BASIS 71 (22 December 2026, release V1.7) K4 has one more end, on one fragment of held rings of the rebuilt occupant** (row 4273): clauses 25 to 28 together, for two members of one context of m times n held rings. The author ruled K4 discharged there and only there (record 257); the scope is on [the Calls page](../Calls). It says nothing of two occupants at one place. **At BASIS 81 (24 December 2026, release V1.9), for one drawn example, the twenty ends of record stand on the calculus of the Laws of Form alone, with 31 readings disclosed. This says what the drawing proves, and nothing of the world.** The number beside the calculus was 2 at V1.8 and 13 at V1.7. K4's end is now `K4_on_the_page` ([row 5683](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_On_the_page_what_is_recorded_stays_so_the_bill_counts_the_marks_that_stay_and_B06s_nine_sentences_K1_to_K5_and_the_closing_theorem_ask_for_no_price_or_room.lean), records 283 and 284). **The older K4 end at a pair of places (row 2272) is retired as an end** (record 266); it stays in the tree as a theorem. P10 left the count with it, and so did the sentence that the grid has three directions. So two things prepared apart and then brought to one place are outside the claim from here on; neither sentence is derived, and both stay installed. The wider form of K4's end is on held rings, for two members of one context, proved with the rule for what follows a kept record left open ([row 5606](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open.lean), records 269 and 276). It certifies both executions, the outputs the two words draw, their full support and the bill, and promises nothing of the final book. Row 4273 keeps the stronger assertion, and K4's discharge still names it (record 257). The relay's law and the tick law are no longer shown open, since no end of record needs them. Where the sections below call P10 counted, that is as at V1.7. Each step is on [the Calls page](../Calls). The files of these ends are in the chain of [the Calls board](../Calls). The boxes, the older cards, the file list and the audit below are this board's own, as at V1.7. For an arbitrary fragment, K4 and the gluing theorem are not typed.

## The chain on this page

```mermaid
flowchart TD
    R492["<b>Row 492 · the walk through any links</b><br/>a discrete-time quantum walk on ℤ³<br/>in a ℤ₄ lattice gauge field"]
    R493["<b>Row 493 · least flux</b><br/>on period-two patterns, every mixed<br/>pattern costs at least one odd plaquette"]
    R495["<b>Rows 495–496 · K in the plane and in space</b><br/>A2's cheapest flux with the unit everywhere"]
    R500["<b>Row 500 · the tube array</b><br/>K, closure, homogeneity and one odd plaquette:<br/>straight flux tubes, one chirality or the checkerboard"]
    R497["<b>Row 497 · the hand</b><br/>h = Im Δ, a Bargmann invariant,<br/>reverses when every link is conjugated"]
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
    E64["<b>K4's end of record, BASIS 64</b><br/>at a pair of places, on two whole<br/>Gaussian numbers per heading (row 2272)"]
    SUP["<b>The relay's law and the tick law</b><br/>supplied model choices: open"]
    TF -.-> E64
    SUP -.- E64
    E71["<b>K4 on one fragment of held rings, BASIS 71</b><br/>two members of one context: clauses 25 to 28<br/>together (row 4273)"]
    P10["<b>P10 · two occupants at one place</b><br/>one turn shared, the same way round:<br/>ruled, counted, not derived (record 240)"]
    P10 --> E64

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    classDef target fill:#ffffff,stroke:#666,stroke-width:2px,stroke-dasharray:5 4,color:#222;
    class R492,R493,R497,R501,R503 proved;
    class R495,R500,R499,R504,TF,E64,E71 onrulings;
    class P10 rulings;
    class SUP open;
    class CK proved;
    style CK stroke-dasharray:5 4
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
    end
    KEY ~~~ R492
```

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |

The same colours mean the same thing on every page. A dashed green box is proved but not yet in this repository.

## The setting

Symbols follow [NOTATION.md](../../NOTATION.md): lattice gauge theory for the links, quantum walks for the steps.

> **The walk in a $\mathbb Z_4$ gauge field** (row 492)
>
> ```math
> (W_\mu\psi)(x) \;=\;
> \begin{pmatrix}
> U_\mu(x-\hat\mu)\,\big[\psi_+ + i\,\psi_-\big](x-\hat\mu) \\[4pt]
> U_\mu(x)^{-1}\,\big[\psi_+ - i\,\psi_-\big](x+\hat\mu)
> \end{pmatrix},
> \qquad
> U_\mu(x) = i^{\,n_\mu(x)}
> ```
>
> where
> - $x\in\mathbb Z^3$ is a site, $\mu\in\{1,2,3\}$ an axis, and $\hat\mu$ the unit step along it;
> - $\psi(x) = \big(\psi_+(x),\psi_-(x)\big)\in\mathbb C^2$ is the field at $x$. Here $\psi_+$ moves with the axis and $\psi_-$ against it;
> - $n_\mu(x)\in\mathbb Z_4$ is the link from $x$ to $x+\hat\mu$, and $U_\mu(x)$ is its link variable;
> - $W_\mu = S_\mu C$ is one tick: the coin $C=\left(\begin{smallmatrix}1&i\\1&-i\end{smallmatrix}\right)$, then the conditional shift $S_\mu$ through the links.
>
> The field strength on the plaquette with lower corner $x$ in the $\mu\nu$ plane,
>
> ```math
> F_{\mu\nu}(x) \;=\; n_\mu(x) + n_\nu(x+\hat\mu) - n_\mu(x+\hat\nu) - n_\nu(x) \pmod 4,
> \qquad
> U_{\mu\nu}(x) = i^{\,F_{\mu\nu}(x)},
> ```
>
> is the Wilson loop round that plaquette. A gauge transformation $n_\mu(x)\mapsto n_\mu(x)+g(x+\hat\mu)-g(x)$ leaves every $F_{\mu\nu}$ unchanged.

**Physically,** this is a coined discrete-time quantum walk in a background $\mathbb Z_4$ gauge field. The coin is $\sqrt2$ times a unitary. A closed walk feels the links only through the Wilson loops it encloses.

## Theorem cards

### 1 · The hand is a Bargmann invariant, and conjugating the links reverses it

> ```math
> h(T_1,T_2,T_3) \;=\; \operatorname{Im}\Delta(T_1,T_2,T_3),
> \qquad
> \Delta(T_1,T_2,T_3) = \operatorname{tr}(T_1T_2T_3),
> \qquad
> h\big[\,\bar n\,\big] \;=\; -\,h\big[\,n\,\big]
> ```
>
> where
> - $T$ is a site's **table** for a word, $T_{ij}=\overline{r_i}\,r_j$. Here $r=(r_1,r_2)$ is what the word reads at a site from a unit held in $\psi_+$ and in $\psi_-$;
> - each table has rank one, so $\Delta$ is the **Bargmann invariant** of three rays, up to normalisation and complex conjugation; its phase is a geometric (Pancharatnam) phase;
> - $h[n]$ is the hand of the same three words read through links $n$, and $\bar n = -n$ reverses every link, so $U_\mu\mapsto\overline{U_\mu}$.

**The physics.** Reversing every link is complex conjugation of the dynamics: it swaps $i$ with $-i$. No real quantity can tell the two apart, but the imaginary part of a three-point invariant can, and it changes sign. The hand is therefore the observable that says which complex structure a site uses. Clause 27 asks exactly this: two systems joined must use the same $i$.

**The math, step by step.** Let $D=\operatorname{diag}(1,-1)$.

1. **Conjugating the links conjugates the reads** (`tick_mirF`, `readRow_negL`). The mirror map, which conjugates $\psi_+$, negates and conjugates $\psi_-$, and multiplies by a site-dependent power of $i$, carries a tick through $n$ to a tick through $\bar n$, a quarter turn back. So for every word of ticks, every pair of sites and either side, there is a unit $\varepsilon$ with
   ```math
   r[n] \;=\; \varepsilon\, D\, \overline{r[\bar n]}, \qquad |\varepsilon| = 1 .
   ```
2. **So each table is conjugated, with its off-diagonal entries reversed** (`table_negL`):
   ```math
   T_{ij}[n] = \overline{r_i[n]}\,r_j[n] = |\varepsilon|^2 D_{ii}D_{jj}\,\overline{T_{ij}[\bar n]},
   \qquad
   T[n] = D\,\overline{T[\bar n]}\,D .
   ```
3. **The $D$'s cancel in a product of three, leaving the conjugate** (`trace_turned`). Since $D^2=1$,
   ```math
   \Delta[n] = \operatorname{tr}\big(D\overline{T_1}D\cdot D\overline{T_2}D\cdot D\overline{T_3}D\big)
   = \operatorname{tr}\big(\overline{T_1}\,\overline{T_2}\,\overline{T_3}\big)
   = \overline{\Delta[\bar n]} .
   ```
4. **So the hand changes sign** (`hand_turned`): $h[n] = \operatorname{Im}\overline{\Delta[\bar n]} = -h[\bar n]$.

The same step shows that a unitary change of basis, $T\mapsto VTV^{*}$ on all three, leaves $\Delta$ and so $h$ unchanged.

**Checked numerically.** On 200 random link fields, with random words, sites and sides, step 1 and the sign change of step 4 agree exactly with a direct simulation ([`checks/check_k4_cards_1_3.py`](checks/check_k4_cards_1_3.py), sha256 `41548675…`).

**In Lean:** `APFOne.TheHandOfAPlace.through_the_links_turned_over_every_hand_of_three_tables_is_reversed`; `a_unitary_table_on_both_sides_leaves_the_hand`.

### 2 · A site sees its complex unit exactly where the flux beside it is odd

> ```math
> h\big(T_\varnothing,\; T_{\hat 1},\; T^{\,\mathrm e}\big)(x) \;=\; -2\,\sin\!\Big(\frac{\pi}{2}\,\Phi_{\mathrm e}(x)\Big),
> \qquad
> \Phi_{\mathrm e}(x) \;=\; F_{12}(x) + F_{12}(x-\hat2)
> ```
>
> ```math
> \text{so}\qquad h \neq 0 \;\iff\; \Phi_{\mathrm e}(x) \in \{1, 3\}
> ```
>
> where
> - $T_\varnothing$ is the table of the empty word at $x$, read on the $+$ side: $T_\varnothing = \left(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right)$;
> - $T_{\hat1}$ is one tick $W_1$, read at $x+\hat1$ on the $+$ side: $T_{\hat1} = \left(\begin{smallmatrix}1&i\\-i&1\end{smallmatrix}\right)$, whatever the links;
> - $T^{\,\mathrm e}$ is the **east loop table**: the word $W_1W_2W_1W_2$ run from $x$ and read back at $x$ on the $-$ side;
> - $\Phi_{\mathrm e}(x)$ is the flux through the two plaquettes east of $x$. The west, south and north loop tables read $\Phi_{\mathrm w},\Phi_{\mathrm s},\Phi_{\mathrm n}$ in the same way, from the words $W_1W_2W_1W_2$ and $W_2W_1W_2W_1$ on either side.

**The physics.** The loop word splits the walker into two paths that meet again at $x$. Each path runs round one of the two plaquettes, in opposite senses, and picks up that plaquette's Wilson loop. Their interference carries the Aharonov–Bohm phase $i^{\Phi_{\mathrm e}}$ of the flux between them. If $\Phi_{\mathrm e}$ is $0$ or $2$, a phase of $\pm1$, every amplitude the site reads can be taken real and the hand vanishes: no complex structure is visible. Only an odd flux, a quarter flux quantum $\pm\pi/2$, makes the reads irreducibly complex.

**The math, step by step.** Work at the origin; statement 6 of row 497 moves the result to every site. Write

```math
X = U_{12}(x-\hat2) = i^{\,F_{12}(x-\hat2)},
\qquad
Y = \overline{U_{12}(x)} = i^{-F_{12}(x)}.
```

1. **Each read is a sum of two paths** (`loopA_false_rows`). The loop word, read back on the $-$ side, gives
   ```math
   r_1 = iX - iY, \qquad r_2 = X + Y .
   ```
   $X$ is the path round the plaquette south-east of $x$, and $Y$ the path round the one north-east of it, traversed the other way.
2. **The hand is the real part of one entry** (row 497, statement 5). With $T_\varnothing$ and $T_{\hat1}$ as above,
   ```math
   \operatorname{tr}\big(T_\varnothing T_{\hat1} T\big) = T_{11} + i\,T_{21},
   \qquad
   h = \operatorname{Im}\big(T_{11} + i\,T_{21}\big) = \operatorname{Re} T_{21} = \operatorname{Re} T_{12},
   ```
   since $T_{11}=|r_1|^2$ is real and $T_{21}=\overline{T_{12}}$.
3. **That entry is the interference term** (`re_of_the_rows_against`):
   ```math
   \operatorname{Re} T_{12}
   = \operatorname{Re}\Big(\overline{(iX - iY)}\,(X+Y)\Big)
   = -2\,\operatorname{Im}\big(X\,\overline{Y}\big).
   ```
4. **The interference term is the Wilson loop of the flux** (`qtC_mul_star`):
   ```math
   X\,\overline{Y} = i^{\,F_{12}(x-\hat2)}\; i^{\,F_{12}(x)} = i^{\,\Phi_{\mathrm e}(x)},
   \qquad\text{so}\qquad
   h = -2\,\operatorname{Im}\, i^{\,\Phi_{\mathrm e}(x)} = -2\,\sin\!\Big(\frac{\pi}{2}\,\Phi_{\mathrm e}(x)\Big).
   ```
5. **Odd flux, and only odd flux** (`im_qtC_ne_zero`). Since $\sin(\pi\Phi/2)$ takes the values $0,\,1,\,0,\,-1$ for $\Phi=0,1,2,3$, $h\neq0$ exactly when $\Phi_{\mathrm e}(x)$ is odd. With the other three sides, a site sees its unit exactly where the flux on some side of it is odd.

**In Lean:** `APFOne.TheHandOfAPlace.the_east_loop_table_reads_the_flux_east_of_the_place`; `a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd`.

**Checked numerically.** On 300 random $\mathbb Z_4$ link fields, the rows of step 1 and the hand of step 4 agree exactly with a direct simulation of the walk ([`checks/check_card2.py`](checks/check_card2.py), sha256 `125b973d…`).

### 3 · The least cost gives the tube form

> ```math
> \kappa(x) \;\ge\; \tfrac14 \quad\text{at every site } x,
> \qquad
> \kappa \equiv \tfrac14 \;\iff\; K \text{ holds, with no standing hold and no knock}
> ```
>
> ```math
> \text{the tube form:}\qquad
> n_2(x) = \Big\lfloor \tfrac{x_1+1}{2} \Big\rfloor \bmod 4 \;\;(x_2 \text{ even}),\qquad
> n_2(x) = 0 \;\;(x_2 \text{ odd}),\qquad
> n_1 = n_3 = 0
> ```
>
> where
> - $\kappa(x)$ is A2's **cost** at a site: each odd plaquette costs one record, shared by its four corners. A standing hold or a knock $Z_x$ costs at least as much (record 135, call 53 (a));
> - $K$ is the flux pattern of rows 495 and 496: A2's cheapest, with the unit seen at every site;
> - in the tube form, $F_{12}(x)=1$ exactly when $x_1$ and $x_2$ are both even, and $F_{12}(x)=0$ otherwise. That is one quarter flux quantum in every $2\times2$ cell, threading straight tubes along axis 3.

**The physics.** Every site must see a complex unit (card 2), so every site needs an odd flux beside it. Flux costs records. The cheapest way to put an odd plaquette beside every site is one per $2\times2$ cell, and homogeneity and closure in space line those plaquettes up into straight flux tubes. Homogeneity still allows two arrangements: one chirality for the whole world, or a checkerboard of opposite chiralities. Card 1 separates them. Under the checkerboard, a neighbouring cell reads $-i$ where this one reads $i$, so clause 27 fails. The tube form is left.

**The math, step by step** (rows 500 and 504, with 497 and 499):

1. **Each site's cost counts its odd plaquettes** (`the_price_of_a_place_is_a_quarter_just_where_it_has_one_loop_square_no_hold_and_no_knock`, `with_a_loop_square_a_hold_or_a_knock_at_a_place_its_price_is_at_least_a_quarter`). A site is a corner of four plaquettes in each plane, and each odd plaquette costs $\tfrac14$ at each corner. So
   ```math
   \kappa(x) \;=\; \tfrac14\,\#\{\text{odd plaquettes at } x\} \;+\; (\text{holds and knocks at } x),
   ```
   and $\kappa(x)\ge\tfrac14$ wherever the site has its unit from a plaquette, a standing hold or a knock. Equality holds exactly when there is one odd plaquette and neither of the others.
2. **Holds are all or none** (`every_place_alike_keeping_which_places_hold_makes_them_all_or_none`). If every site is alike, including in which sites hold, then no site holds or every site does. A world of standing holds pays at every site, as well as for the unit.
3. **The least cost everywhere is $K$** (`with_holds_and_knocks_priced_A2s_price_is_at_least_a_quarter_everywhere_and_a_quarter_everywhere_just_where_K_holds_with_no_hold_and_no_knock`):
   ```math
   \kappa \equiv \tfrac14 \;\iff\; K,\ \text{no hold, no knock}.
   ```
4. **$K$ with closure and homogeneity gives straight tubes** (row 500, `one_hand_for_the_world_or_the_checkerboard`). With one plaquette of odd flux across axis 3, the quarter turn about it keeps every count. So no tube runs across axes 1 or 2, every section is the same array at every height, and every count is $F$ or $-F$. Two patterns remain: one chirality everywhere, or chiralities alternating as a checkerboard of cells.
5. **Clause 27 removes the checkerboard** (row 497, statements 7 to 10; row 499). Moving one cell over, the checkerboard becomes its own conjugate, $n(x+2\hat2) = \bar n(x)$. So by card 1 every hand changes sign there,
   ```math
   h(x + 2\hat2) \;=\; -\,h(x) \quad\text{(checkerboard)},
   \qquad
   h(x + 2\hat2) \;=\; h(x) \quad\text{(tube form)},
   ```
   and every real map carrying one cell's words to the next sends $i$ to $-i$. The two cells do not share one $i$.
6. **The tube form meets every condition** (`the_tube_form_with_no_hold_and_no_knock_is_every_place_alike_and_its_price_is_a_quarter_everywhere`). Its $F_{12}$ is $1$ exactly on the plaquettes whose lower corner has $x_1$ and $x_2$ even. So every site is a corner of exactly one odd plaquette, and $\kappa\equiv\tfrac14$.

**Checked numerically** ([`checks/check_k4_cards_1_3.py`](checks/check_k4_cards_1_3.py)):
- the tube form's $F_{12}$ is $1$ exactly on the even plaquettes;
- every site is a corner of exactly one odd plaquette;
- the east hand is $-2$ at the origin and $-2$ one cell over under the tube form, but $-2$ and $+2$ under the checkerboard.

**What this card does not claim:** that the rulings it rests on are derived, or that K4 holds for an arbitrary fragment.

## Theorem cards: the ends on held rings (BASIS 81)

These cards are for results that became ends of record on 23 December 2026. Their files are in the chain of [the Calls board](../Calls), and this board's `Board.lean` does not import them. Each card was written from the statement in the Lean file, and the builder read each against its statement (builder 675 and 676). They are in `APFBuilder.AddedUp`: a family is scored by its members' own scores added up, which is a disclosed reading and not a premise (record 276). The symbols are defined in each card and are not yet in [NOTATION.md](../../NOTATION.md).

**What the end of record says since BASIS 81.** The end of record is `APFBuilder.TheBookDrawn.K4_on_the_page` ([row 5683](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_On_the_page_what_is_recorded_stays_so_the_bill_counts_the_marks_that_stay_and_B06s_nine_sentences_K1_to_K5_and_the_closing_theorem_ask_for_no_price_or_room.lean)): card H6, said of one drawn example. In that example the rings are Spencer-Brown's eight-mark modulators, started settled beside a reference ring. The two movers, and a place for the record of each output, are drawn too (records 283 and 284). A hold is a list of lines crossed. The cards say each result in its wider form, for held rings made of anything. That form stays in the tree, and it needs what the example does not: call 8 (a context is held rings), record 193 and B06. None of them is counted now, because no end of record takes them as given.

**The setting, for every card.** A context of $n$ held rings is read against one more, ring 0. A **reading** $p$ says, for each of the $2n$ listed outputs, marked or not. A family $P$ of readings has a **number** $z(P)\in\mathbb C^{n}$, one Gaussian number for each ring. A **run** $w$ is a list of ring moves (knocks and exchanges); it acts on numbers by a matrix $R(w)\in M_n(\mathbb C)$. A **hold** keeps no record. A **drawing** keeps one record and costs $\varepsilon>0$. The **book** is the set of records kept. Two things are supposed of what may be done: with an empty book a hold can be done and leaves it empty, and a drawing can be made exactly at a marked output and leaves the rings as they are. What may be done once a record is kept is left open (record 269).

### H6 · K4: two members of one context compose, and no run of the one changes an answer of the other

> ```math
> [\,\iota_1(X),\iota_2(Y)\,]=0,\qquad
> \iota_1(i\mathbb 1)=i\mathbb 1=\iota_2(i\mathbb 1),\qquad
> \big\langle\, \iota_1(M_m)\cup\iota_2(M_n)\,\big\rangle_{\mathbb R} = M_{mn}(\mathbb C)
> ```
>
> where
> - the context has $m\cdot n$ held rings, $m,n\ge2$, and its two **members** have $m$ and $n$;
> - $\iota_1: M_m(\mathbb C)\to M_{mn}(\mathbb C)$ and $\iota_2: M_n(\mathbb C)\to M_{mn}(\mathbb C)$ embed each member's readout in the context's;
> - $\langle\cdot\rangle_{\mathbb R}$ is the real algebra generated.

**The physics.** This is the tensor product, with its four marks. The two members' observables commute. Doing nothing to one is doing nothing. One knock of all of either member's rings is one knock of the whole context, so the two share one $i$. And together they generate everything the context can read. Two further facts are what a physicist would call locality: a member's question, asked of a pair, is answered as if the member were alone, if what the other member holds is not nought; and no run of the other member changes the answer. Nothing is said of sorting by an answer kept there.

**The math, step by step** (`APFBuilder.AddedUp.K4_for_any_rule`, [row 5606](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open.lean)):
1. **The embeddings are of runs.** A member's run, done on the context, has the embedded matrix. What is null for a member is null in the context, and nothing else is. Each $\iota$ is one to one and keeps the adjoint.
2. **Clause 25, commuting.** $\iota_1(X)$ and $\iota_2(Y)$ commute, and so do the two members' holds on everything the context holds.
3. **Clause 26, unital.** $\iota(\mathbb 1)=\mathbb 1$, and the empty run embeds as the empty run.
4. **Clause 27, one orientation.** $\iota_1(i\mathbb 1)=\iota_2(i\mathbb 1)=i\mathbb 1$.
5. **Clause 28, generating.** The two images generate $M_{mn}(\mathbb C)$ as a real algebra. Every matrix $Z$ of Gaussian integers has $4Z$ as the number of an actual family of runs, each a run of one member then a run of the other.
6. **Either order.** The two members' runs and a test can be done in either order from an empty book, drawing the same outputs, at the same bill, $\varepsilon$ for each output drawn.
7. **Alone, and untouched.** $\sigma_L(F\times G,\ \iota_1 S)=\sigma_L(F,S)$ when what $G$ holds is not nought, and $\sigma_L$ of a first-member question is unchanged by any run of the second.

**Scope** (records 257, 269 and 276, Auditor 290 and 311). These are two members of **one** context, listed and calibrated against the one ring 0. Two occupants prepared apart and brought to one place are not covered: that was P10, and it is outside the claim (record 266). Nothing is promised of the final book once a record is kept; row 4273 keeps the stronger assertion, and K4's discharge names it.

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

## Open, and narrowed from V1.5 to V1.6

Research rows carried into the tree with V1.6. No end of record imports them, and none changes the count. P10, the ruling of 20 November that two things at a place share one quarter turn, stays charged once, at the pairing.

- **P10 at one pair (rows 3630, 3631, 3656 and 3657).** For a joint additive in each member and valued in the Gaussian integers, two checks at one pair of nonzero numbers, that the two turns agree and that turning both is a half turn, give the shared turn at every pair, with no assumption on how the first turn acts. One check alone does not.
- **Like members (record 235; rows 3632, 3659 and 3674).** With steps additive, a step turning both members a quarter turn is minus one on every joint on P10's sheet and the unit on the other. On P10's sheet a joint beside its turned copy leaves nothing, and for the predictor and B01 that is the only place the sign is seen. On the other sheet the sum doubles. On a raw block the sum survives for the raw pair of any two nonzero members, and vanishes exactly where the two single knocks already agree (Auditors 231 and 233; Seeker 317).
- **Why P10 is not derived.** The product store and the conjugate store are built from the same two rings: each ring's knock is i, and every test of one ring alone reads alike. They differ only in how the joint takes the second ring's turn, and physics has both (like charges; a charge and its opposite).
- **Entanglement from sums of pairs (rows 3610, 3611, 3628, 3629, 3639 and 3654).** On P10 read ring by ring, a sum of two pairs is no mixture of pairs. With Gaussian-fifth settings it scores 14/5 on CHSH, where every mixture of pairs scores at most 2 (the Auditor finds the sharp ceiling for these settings is 8/5). The verdict does not need P10's sign. In these rows the settings are supplied as member tests side by side, and 14/5 is a value of the K2 reading: reading it as a correlation of outcomes needs a weight read as a probability, which is open (the Map board).
- **Locality on sums of pairs (rows 3640 and 3653).** A step acting member by member is a Kronecker product, with additivity of steps assumed. A test that reads as products on pairs is a Kronecker product, by polarization.
- **Still open:** a native meeting of two members at one place; the native run of the relative test (rows 3675 and 3676: nought then one for like members, nought then nought on the other sheet); one plane at the joint with the first knock acting as i.

## Open, and narrowed since V1.6

Most of the research rows of this release bear on P10. **None derives it, and it stays charged once, at the pairing.** It is now worded in two sentences (record 240): "At one place, two occupants hold pairs of their two numbers and sums of such pairs, and nothing more. A turn of either of the two is a turn of what their joint holds, the same way round."

- **It comes down to one yes or no.** For a joint read additively onto one plane, with each member's knock acting by a fixed map, the two turns are equal or opposite. Equal gives the product, and opposite gives the conjugate.
- **No fact of one ring chooses.** Both ways are built from the same rings, at the same price. No word of the grid's steps refuses either.
- **What the author's meanings give.** On his meaning of an occupant's "own step" (records 247 and 248), a turn of either is a turn of what the two hold. The Auditor classes that as a case of the same premise, so it is moved and not removed.
- **Two members of one context share the turn by theorem** (row 4273). That two occupants at one place are two members of one context is a restatement of P10, and is not ruled.
- **What a native trial shows** (Void and the Seeker, rows 4053 to 4355). On the original two-ring occupant, a paid test can tell the two directions apart, and the original service does not oblige the joint to forget the difference.

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings, which are taken as given and not derived. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged, by the author's ruling, only in the scopes of records 253, 255, 256, 257 and 258, on one fragment of held rings. Nothing is claimed of them for an arbitrary fragment.
