# The map · From the mark to the far end

The far end is what a quantum theory finally delivers. Its **effects** are positive operators below the identity. Its **states** are density matrices. Its **trace rule** reads the weight of an effect on a state as $\operatorname{tr}(\rho E)$. Paper 5 calls a fragment of the world **sound** when it can be written this way. This page shows how the chain reaches that target. In the tube-form world it does so completely, at every situation. For an arbitrary fragment it is reached only through a final step that changes the form, not the content.

> **Status.** In the tube-form world the assembly theorem is proved with no hypothesis: the far end as ruled holds at every situation. That this world is the world of record rests on records 134 to 138. For any fragment, two conditional theorems are proved: the trace-duality step, and the observation that the sound form needs no complex theory. **At BASIS 64 (16 December 2026, release V1.5) K5 and the far end have ends of record:** the K5 end on two whole Gaussian numbers per heading (row 2277, record 221); the far end on the occupant's fragment on n rings, by clause 11 and trace duality (row 2287, record 224); and its item (vi), the occupant's runs as the fragment's processes, each acting by one Kraus operator (row 2291, record 225). Its states are rank-one, so state saturation holds only at one ring. They stand on the inputs listed on [the Calls page](../Calls). **At BASIS 71 (22 December 2026, release V1.7) two more ends stand on one fragment of held rings of the rebuilt occupant:** K5's clauses 29 to 32 for each member beside the other member of its context (row 4321), which the author ruled discharged there and only there (record 258); and the six items of Paper 5's closing theorem together on that fragment (row 4344, record 259), with a share of whole bills in item (iv) in place of an outcome probability. States, measurements and channels are approached there as near as asked. The scopes are on [the Calls page](../Calls). **At BASIS 81 (24 December 2026, release V1.9), for one drawn example, the twenty ends of record stand on the calculus of the Laws of Form alone, with 31 readings disclosed. This says what the drawing proves, and nothing of the world.** The number beside the calculus was 2 at V1.8 and 13 at V1.7. K5's end and the closing theorem's are now `K5_on_the_page` and `the_closing_theorem_on_the_page` ([row 5683](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_On_the_page_what_is_recorded_stays_so_the_bill_counts_the_marks_that_stay_and_B06s_nine_sentences_K1_to_K5_and_the_closing_theorem_ask_for_no_price_or_room.lean), records 283 and 284). The far end on n rings is said of lines crossed on the drawing ([row 5675](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFSib_The_older_far_end_and_the_older_fragment_hold_in_lines_crossed_on_the_occupant_drawn_in_marks.lean)). The older K5 end is replaced by one on two held rings ([row 5608](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings.lean), records 267 and 276); its seventh part, on two ways and the fold, is not carried. It is now said of two data rings of the drawing (`the_older_K5_on_the_page`, row 5683). The older K4 end is retired (record 266). The wider forms of K5 and the closing theorem, on held rings, are proved with the rule for what follows a kept record left open ([row 5606](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open.lean), records 269 and 276); rows 4321 and 4344 stay in the tree, and records 258 and 259 still name them. Item (iv) is still a share of whole bills and not a chance. Rows 2287 and 2291, the far end on n rings and its item (vi), stay in the tree; their results are ends of record as said in row 5675. No item is shown open. Each step is on [the Calls page](../Calls). The files of these ends are in the chain of [the Calls board](../Calls). The boxes, the older cards, the file list and the audit below are this board's own, as at V1.7. The route from the older ends to the far end on n rings is not typed. The route from K1 through K5 to the far end, for an arbitrary fragment, is not typed. The premises are taken as given and not derived, and nothing here says a weight is a probability.

## The chain on this page

```mermaid
flowchart TD
    WR["<b>The world of record (W-04)</b><br/>the tube form is the world,<br/>derived on records 134–138"]
    W["<b>The tube-form world</b><br/>a cubic lattice with ℤ₄ gauge links,<br/>a quarter flux quantum per 2×2 cell"]
    BR["<b>The bridge</b> (any links)<br/>one way at a place meets the sound target<br/>on a carrier of rank two"]
    KR["<b>Item vi</b><br/>each process acts through<br/>Kraus operators summing to one"]
    R4["<b>Rank four for the joint</b><br/>two ways at a place,<br/>two clauses named"]
    RUL["<b>Rulings of 28 and 30 Nov</b><br/>the assembly theorem; a process includes<br/>a steered tree of its instruments"]
    ASM["<b>The assembly theorem</b><br/>at every situation, the far end as ruled,<br/>no open condition"]
    FEW["<b>The far end, in the tube-form world</b><br/>effects, states and p = tr(ρE): met"]
    TD["<b>Trace duality, any fragment</b><br/>matrix effects and a positive unital<br/>functional per state give density matrices"]
    REAL["<b>No complex theory needed, any fragment</b><br/>a real symmetric representation<br/>gives items i–iv"]
    ROUTE["<b>The route K1 → K5 → far end,<br/>for an arbitrary fragment</b>"]

    WR -. "picks this world" .-> W
    W --> BR --> ASM
    BR --> KR --> ASM
    W --> R4 --> ASM
    RUL --> ASM
    ASM --> FEW
    TD -.-> ROUTE
    REAL -.-> ROUTE
    E5["<b>K5's end of record, BASIS 64</b><br/>on two whole Gaussian numbers<br/>per heading (row 2277)"]
    EF["<b>The far end on n rings, BASIS 64</b><br/>the occupant's fragment has the sound form (row 2287);<br/>item (vi): its runs as processes (row 2291)"]
    GAP["<b>The route from the K4 and K5 ends<br/>to the far end</b>"]
    E5 -.-> GAP
    GAP -.-> EF
    TD --> EF
    E71["<b>K5 on one fragment of held rings, BASIS 71</b><br/>each member beside the other member<br/>of its context (row 4321)"]
    CT["<b>The closing theorem on that fragment, BASIS 71</b><br/>Paper 5's six items together; item (iv) as a share<br/>of whole bills, not a chance (row 4344)"]
    CH["<b>That an answer comes with a chance,<br/>and that a share is one</b>"]
    E71 --> CT
    CT -.-> CH

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    class W,BR,KR,R4,ASM,FEW,TD,REAL proved;
    class WR,E5,EF,E71,CT onrulings;
    class RUL rulings;
    class ROUTE,GAP,CH open;
    subgraph KEY["Key"]
        direction LR
        k1["Proved in Lean"]:::proved
        k2["Proved on the author's rulings"]:::onrulings
        k3["Rulings, readings, inputs taken as given"]:::rulings
        k4["Not yet typed"]:::open
    end
    KEY ~~~ WR
```

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |

The same colours mean the same thing on every page.

## Theorem cards

Symbols follow [NOTATION.md](../../NOTATION.md).

### 1 · The bridge: record weights are squared amplitudes, and they add up

> ```math
> w_\pm(y) \;=\; \big|\, f\,r_1(y) + b\,r_2(y) \,\big|^{2},
> \qquad
> \sum_{y}\big(w_+(y) + w_-(y)\big) \;=\; 2^{\,t}\,\big(|f|^{2} + |b|^{2}\big)
> ```
>
> where
> - $\psi_+=f$ and $\psi_-=b$ are held at a site $x$, and nothing elsewhere;
> - $r(y)=\big(r_1(y),r_2(y)\big)$ is what a word of $t$ ticks reads at $y$, on side $+$ or $-$, from a unit in each slot;
> - $w_\pm(y)$ is the **record weight** at $y$ on that side;
> - the sum runs over every site the word reaches. The factor $2^{t}$ is the coin's: $C^{*}C = 2\cdot\mathbb 1$.

**The physics.** The walk is linear and commutes with multiplication by $i$, so what reaches a detector is a complex amplitude $f r_1 + b r_2$, and the recorded weight is its squared modulus. The total weight is conserved up to the coin's fixed factor, the discrete form of unitarity. Scaled by $2^{-t}$, each measurement's effects are positive contractions summing to the identity, each mixture is a density matrix, and the weight of an effect on a state is $\operatorname{Re}\operatorname{tr}(\rho E)$. Those are items (i) to (iv) of the sound target, on a carrier of rank two at every site.

**The math, step by step** (`APFBridge`):
1. **Linearity** (`runThrough_lin2`, `runThrough_iTurn`). Every word of ticks is additive, keeps whole multiples site by site, and commutes with multiplication by $i$. So the read at $y$ is $f\,r_1(y) + b\,r_2(y)$.
2. **Each tick doubles the weight.** With the coin $C=\left(\begin{smallmatrix}1&i\\1&-i\end{smallmatrix}\right)$,
   ```math
   |\psi_+ + i\psi_-|^2 + |\psi_+ - i\psi_-|^2 \;=\; 2\big(|\psi_+|^2 + |\psi_-|^2\big),
   ```
   and the shift only moves the two parts and multiplies them by phases $U_\mu^{\pm1}$. So $t$ ticks multiply the total by $2^{t}$.
3. **So a measurement's weights sum to $2^{t}$ times the input's weight**, and its outcome matrices sum to $2^{t}\cdot\mathbb 1$.
4. **Scaling by $2^{-t}$ gives the sound target** (`one_rank_for_the_bridges_at_every_place`): positive contractions $E$ with $\sum_k E_k=\mathbb 1$, density matrices $\rho$, and weight $\operatorname{Re}\operatorname{tr}(\rho E)$, on $\mathbb C^2$ at every site.

**Checked numerically.** On 200 random link fields and words of up to six ticks, the total weight is $2^{t}(|f|^2+|b|^2)$ every time ([`checks/check_map_cards.py`](checks/check_map_cards.py), sha256 `02104996…`).

**Not claimed:** that a weight is a probability.

### 2 · The assembly theorem: the far end as ruled, at every situation

> ```math
> \forall\, s_0:\qquad \mathcal F(s_0) \text{ meets the far end as ruled}
> ```
>
> where
> - $s_0$ is any situation of the tube-form world;
> - $\mathcal F(s_0)$ is the fragment of labelled instrument trees at $s_0$, with the process trees as its processes. Its instruments are the world's own: the clean gadget, the $x$-reading, the quarter word and the weak gadget;
> - **the far end as ruled** is:
>   1. a sound representation on $\mathbb C^2$;
>   2. item (vi): each process $\mathcal E$ acts through Kraus operators, $\mathcal E(\rho)=\sum_k K_k\rho K_k^{*}$ with $\sum_k K_k^{*}K_k=\mathbb 1$;
>   3. the closure reading of saturation: effects, states and measurements with any number of outcomes;
>   4. `KProcessUnitary`: every unitary is approached by a process.

**The physics.** This is the whole far end, met in one concrete world with no hypothesis left open. Instruments act as quantum operations in Kraus form, every finite measurement is available, and the dynamics comes arbitrarily close to every unitary on the site's qubit.

**The math, step by step** (`APFAssembly.from_the_mark_to_the_far_end_as_ruled_for_the_one_world`):
1. **The theorem of record** (row 85) is carried as stated, by its own type: in the tube-form world each of Paper 5's clauses holds with its parts.
2. **Instruments at every situation.** For each $s_0$ there are instruments whose operators and next situations are exactly the four gadgets named above.
3. **Item (vi).** Each process tree acts on a mixture through the operators along its leaves, and these satisfy $\sum_k K_k^{*}K_k=\mathbb 1$.
4. **Closure.** Labelled trees approach every effect, state and measurement of every number of outcomes.
5. **Unitaries.** The process trees come near each gate, so every unitary on $\mathbb C^2$ is approached.

This card is a composition of theorems on other pages and in the tree. Its numerical content is checked there, in the bridge (card 1) and the tube form ([K4](../K4)).

**Its scope:** the tube-form world. That this world is the world of record is W-04, on the author's records 134 to 138.

### 3 · For any fragment: trace duality, the last step

> ```math
> \varphi_s(A) \;=\; \operatorname{tr}\big(\rho_s\,A\big),
> \qquad
> (\rho_s)_{ij} \;=\; \varphi_s(e_{ji}),
> \qquad
> \rho_s \ge 0,\;\; \operatorname{tr}\rho_s = 1
> ```
>
> where
> - $\pi(E)\in M_n(\mathbb C)$ is a given matrix for each effect $E$: a positive contraction, with each measurement's effects summing to $\mathbb 1$;
> - $\varphi_s$ is, for each state $s$, a linear functional on all of $M_n(\mathbb C)$. It respects the adjoint, $\varphi_s(A^{*})=\overline{\varphi_s(A)}$, has $\operatorname{Re}\varphi_s(A)\ge0$ for $A\ge0$, has $\varphi_s(\mathbb 1)=1$, and gives the fragment's weight, $\operatorname{Re}\varphi_s(\pi(E))$;
> - $e_{ij}$ are the matrix units, and $\rho_s$ is the **density matrix** read off them.

**The physics.** In finite dimensions, a state of a matrix algebra is a density matrix. Given matrices for the effects and positive unital functionals for the states, the fragment has the far end's sound form, items (i) to (iv). This is the last step of Paper 5's soundness theorem, and only that. As the file says, it changes the form, not the content. The hard part is that a fragment *has* such matrices and functionals, and that is what K1 to K5 must supply.

**The math, step by step** (`APFSib.TraceDualityThm`):
1. **A linear functional on $M_n$ is the trace against its matrix.** Writing $A=\sum_{ij}A_{ij}e_{ij}$,
   ```math
   \varphi(A) = \sum_{ij} A_{ij}\,\varphi(e_{ij}) = \sum_{ij} \rho_{ji}A_{ij} = \operatorname{tr}(\rho A),
   \qquad \rho_{ji} = \varphi(e_{ij}).
   ```
2. **$\rho$ is Hermitian**, because $\varphi$ respects the adjoint and $e_{ij}^{*}=e_{ji}$.
3. **$\rho$ is positive.** For any vector $v$, the matrix $(v_i\overline{v_j})$ is positive, and $\langle v,\rho v\rangle=\varphi\big((v_i\overline{v_j})\big)$ has non-negative real part.
4. **$\operatorname{tr}\rho = \varphi(\mathbb 1) = 1$.**
5. **So** $\operatorname{Re}\operatorname{tr}(\rho_s\,\pi(E))$ is the fragment's weight, and items (i) to (iv) hold (`for_any_fragment_effects_and_positive_unital_functionals_give_the_far_ends_sound_form`).

A companion theorem shows the sound form needs no complex theory: a representation by real symmetric matrices also gives items (i) to (iv).

**Checked numerically.** For 300 random states on $M_n(\mathbb C)$, $n\le4$, the matrix read off the matrix units is Hermitian, positive and of trace one, and reproduces the state on a random matrix ([`checks/check_map_cards.py`](checks/check_map_cards.py)).

**Not done (red):** the route from K1 to K5 that would supply these hypotheses for an arbitrary fragment.

**What this page does not claim:** that Born's rule is derived, that the rulings are derived, or that K1 to K5 are discharged for an arbitrary fragment. They are discharged only on one fragment of held rings, in the scopes of records 253, 255, 256, 257 and 258.

## Theorem cards: the ends on held rings (BASIS 81)

These cards are for results that became ends of record on 23 December 2026. Their files are in the chain of [the Calls board](../Calls), and this board's `Board.lean` does not import them. Each card was written from the statement in the Lean file, and the builder read each against its statement (builder 675 and 676). They are in `APFBuilder.AddedUp`: a family is scored by its members' own scores added up, which is a disclosed reading and not a premise (record 276). The symbols are defined in each card and are not yet in [NOTATION.md](../../NOTATION.md).

**What the end of record says since BASIS 81.** The ends of record are `APFBuilder.TheBookDrawn.K5_on_the_page`, `the_closing_theorem_on_the_page` and `the_older_K5_on_the_page` ([row 5683](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_On_the_page_what_is_recorded_stays_so_the_bill_counts_the_marks_that_stay_and_B06s_nine_sentences_K1_to_K5_and_the_closing_theorem_ask_for_no_price_or_room.lean)): cards H7, H8 and H9, said of one drawn example. In that example the rings are Spencer-Brown's eight-mark modulators, started settled beside a reference ring. The two movers, and a place for the record of each output, are drawn too (records 283 and 284). A hold is a list of lines crossed. The cards say each result in its wider form, for held rings made of anything. That form stays in the tree, and it needs what the example does not: call 8 (a context is held rings), record 193 and B06. None of them is counted now, because no end of record takes them as given.

**The setting, for every card.** A context of $n$ held rings is read against one more, ring 0. A **reading** $p$ says, for each of the $2n$ listed outputs, marked or not. A family $P$ of readings has a **number** $z(P)\in\mathbb C^{n}$, one Gaussian number for each ring. A **run** $w$ is a list of ring moves (knocks and exchanges); it acts on numbers by a matrix $R(w)\in M_n(\mathbb C)$. A **hold** keeps no record. A **drawing** keeps one record and costs $\varepsilon>0$. The **book** is the set of records kept. Two things are supposed of what may be done: with an empty book a hold can be done and leaves it empty, and a drawing can be made exactly at a marked output and leaves the rings as they are. What may be done once a record is kept is left open (record 269).

### H7 · K5: every event stays positive beside every reference

> ```math
> (\Phi_E\otimes\mathrm{id}_k)(Z)\ \ge 0 \ \text{ for all } Z\ge0,\ k,
> \qquad
> \Phi_E(X)=\sum_j K_j X K_j^{*},
> \qquad
> \mathrm{ret}(E,P)=\operatorname{Re}\operatorname{tr}\,\Phi_E(\rho_P)
> ```
>
> where
> - $E$ is an **event** of the fragment on a member of $n\ge2$ rings: closed runs, merged inside a branch and kept apart between branches;
> - $\Phi_E$ is the map the event makes on the member's readout;
> - the **reference** is another member, of any size $k$, held beside this one in one context;
> - $\mathrm{ret}(E,P)$ is what the event returns on the preparation $P$, counted in whole bills.

**The physics.** This is complete positivity. Whatever is done to one member is still a sound process when that member is part of a larger whole, with any reference beside it. Every event is a sum of conjugations, the Kraus form. One joint preparation decides, for any map of the member, whether it is completely positive: that is the Choi corner. And normalization is an account of bills: an event returns no more than was there exactly when it never makes a trace grow, and returns just what was there exactly when it keeps every trace.

**The math, step by step** (`APFBuilder.AddedUp.K5_for_any_rule`, [row 5606](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open.lean)):
1. **The reference** is made from the seat by a run of its own, and its steps and this member's go in either order.
2. **Clause 29, the corner.** $M_n(\mathbb C)\otimes M_n(\mathbb C)\cong M_{n^{2}}(\mathbb C)$ by $X\otimes Y\mapsto\iota_1(X)\iota_2(Y)$. The Choi map is one to one and onto. One preparation $D$ of the context has $(\Phi\otimes\mathrm{id})(\rho_D)\ge0$ exactly when $\Phi$ is completely positive.
3. **Clause 30, local extension.** The event's runs done beside a reference give $\Phi_E\otimes\mathrm{id}_k$, and that extension is the only one. If the event returns exactly what was there, every question of the reference reads as before.
4. **The runs are allowed** runs of the context, whatever it holds, closed by any test at the test's own bill.
5. **Clause 31, joint positivity.** $\Phi_E\otimes\mathrm{id}_k$ keeps positive readouts positive for every $k$, and $\Phi_E$ is a sum of conjugations.
6. **Clause 32, normalization.** $\mathrm{ret}(E,P)=\operatorname{Re}\operatorname{tr}\Phi_E(\rho_P)$, with the two equivalences above, and the same account beside a reference.

**Scope** (records 258, 269 and 276, Auditor 291). The reference is the other member of the same context, not a second occupant prepared apart. Bills are counted over fresh launches; no observed frequency is read. K5's discharge names row 4321.

### H8 · The closing theorem: the six items together, with a share of whole bills as the trace rule

> ```math
> \sigma(q,F) \;=\; \operatorname{Re}\operatorname{tr}\big(\rho_F\,E_q\big),
> \qquad
> \sigma\big(q\otimes q',\,F\times G\big)=\sigma(q,F)\,\sigma(q',G),
> \qquad
> \Big\|\,\rho_{p(F)}-\sum_i K_i\,\rho_F\,K_i^{*}\Big\|<\epsilon
> ```
>
> where
> - $q$ is a **question** of the fragment and $E_q$ its effect, a positive contraction;
> - $F$ is a kept family of preparations and $\rho_F$ its density;
> - $\sigma(q,F)$ is the **share of whole bills**: what the question is paid on $F$, out of what all its answers are paid;
> - $K_1,\dots,K_r$ are any matrices with $\sum_iK_i^{*}K_i=\mathbb 1$, a channel, and $p$ is a change of the fragment that comes within $\epsilon$ of it on every state at once. The size $\|\cdot\|$ is taken entry by entry.

**The physics.** These are the six items of Paper 5's closing theorem, together, on this fragment. The observables are the complex matrices. Questions are positive contractions, states are densities, questions asked together sum to the unit, and the number that pairs a state with a question has the form of the trace rule. Two members of one context compose by the whole tensor product, and on a state of each the shares multiply. Every event is completely positive and makes no trace grow. Every effect, density, finite measurement, unitary turn and channel is approached as near as asked.

**The math, step by step** (`APFBuilder.AddedUp.the_closing_theorem_for_any_rule`, [row 5606](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open.lean)):
1. **Every run the bills count is there:** allowed from the reading it starts at, and paying its own whole bill, $\varepsilon$ for each output drawn.
2. **The readout algebra** of $n$ rings is $M_n(\mathbb C)$, for every $n$.
3. **Items (i) to (iv).** The fragment meets the complex sound target on $M_n(\mathbb C)$: $\sigma(q,F)=\operatorname{Re}\operatorname{tr}(\rho_FE_q)$.
4. **Item (v).** Two members compose by the whole tensor product, and the shares multiply.
5. **Item (vi).** Every question's event is completely positive and trace non-increasing, every change is a channel, and the far end as the author ruled it holds.
6. **Every channel is approached** by changes of the fragment, on every state at once.

**Not claimed.** Item (iv) is a share of whole bills. **It is not said to be the chance of an outcome,** and Paper 5's words "every actual outcome probability" are not claimed of it. The Born rule is not derived. States, measurements and channels are approached and not reached. A state is families of preparations kept apart and pooled; not every physical mixture is said to be one. "Two systems" are two members of one context. It is proved on this fragment directly, not from Paper 5's premises S1 to S6 (record 259, Auditor 292). The end's scope names row 4344, which stays in the tree.

### H9 · The older K5 end, on two held rings: three axes and back

> ```math
> C^{*}A_kC=2\,A_{k+1},
> \qquad
> A_jA_k=-A_kA_j\ \ (j\neq k)
> ```
>
> where
> - the member has two held rings, and what it holds is one two-part number $x\in\mathbb C^{2}$;
> - $C$ is the **turn onto the next axis**, the number of two merged runs of the occupant;
> - $A_0,A_1,A_2$ are the questions **along each of three axes**, each the matrix of one run;
> - indices are taken round the three.

**The physics.** A two-part number read along three axes has a qubit's three questions, and no more is shown. The turn takes the question along each axis to the question along the next, and so is back at the first after three. The three questions anticommute, as the Pauli matrices do. A family is told by its ray alone, a size or phase over all of it is not seen, and the three questions settle everything that can be asked of it.

**The math, step by step** (`APFBuilder.AddedUp.the_older_K5_end_on_two_held_rings`, [row 5608](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings.lean)):
1. **The moves are the occupant's own runs,** merged: the turn, the two sides, and the common knock ($i\,\mathbb 1$).
2. **On rays.** With $\mathrm{ray}(P)=z(P)\,z(P)^{*}$, a branch $S$ of runs with number $R$ gives $\mathrm{ray}(S\cdot P)=R\,\mathrm{ray}(P)\,R^{*}$.
3. **As events** the turn and the two sides keep every trace, the common knock changes nothing, and every event is completely positive.
4. **Round the three axes** (`the_turn_goes_round_the_axes`, `the_axes_are_unlike`). Each axis question is the matrix of one run. Beside the end, and not in it, a theorem of its own in row 5401 gives $C^{3}=(2+2i)\,\mathbb 1$ (`three_axes_and_back`).
5. **Told by its ray** (`told_by_its_ray`): rays equal up to a positive size answer every question alike.
6. **Nothing more than the three** (`three_questions_settle_it`): two families that answer the three questions alike answer every question alike.

**Scope** (records 267 and 276). A way with two headings along an axis is read as a member of two held rings; that a way of the grid is such is not shown. The three axes are three questions on two rings: the three directions of space are not derived. The older end's seventh part, on two ways and the fold, is not carried.

## Axiom audit

```
modules: 636; theorems audited: 8335
7 on [Classical.choice, Quot.sound]
6464 on [Classical.choice, Quot.sound, propext]
28 on [Quot.sound]
596 on [Quot.sound, propext]
543 on [propext]
19 on [Classical.choice]
678 on []
outside the standard three: 0 []
```

Every theorem rests on propext, Classical.choice and Quot.sound, or on fewer. None uses sorryAx or any other axiom.

## Entry modules

- `Theorems.Thm_APFAssembly_from_the_mark_to_the_far_end_as_ruled_for_the_one_world_the_theorem_of_record_and_at_every_situation_the_far_end_as_ruled_with_no_open_condition`
- `Theorems.Thm_APFAssembly_from_the_mark_to_the_far_end_as_ruled_on_rank_four_for_the_one_worlds_joint_where_the_carriers_share_a_parity_with_the_effect_and_measurement_clauses_named`
- `Theorems.Thm_APFAssembly_from_the_mark_to_the_far_end_as_ruled_the_theorem_of_record_and_at_every_place_items_i_to_vi_KRank_KTensor_and_the_state_clause_with_the_open_conditions_named`
- `Theorems.Thm_APFAssembly_from_the_mark_to_the_far_end_as_ruled_with_item_v_the_theorem_of_record_and_two_copies_of_the_one_world_side_by_side`
- `Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place`
- `Theorems.Thm_APFBridge_the_bridges_processes_at_a_place_each_act_through_one_kraus_operator_so_item_vi_holds_two_ticks_along_an_axis_move_a_state_and_KProcess_fails`
- `Theorems.Thm_APFBridge_the_x_part_of_every_effect_is_half_the_gap_between_what_a_both_ones_number_and_its_mirror_leave_on_it_so_the_effect_clause_along_x_needs_words_telling_them_apart`
- `Theorems.Thm_APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled`
- `Theorems.Thm_APFOne_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_each_gate_and_the_joint_on_its_named_representation_meets_the_far_end_as_ruled_given_two_clauses`
- `Theorems.Thm_APFOne_two_copies_of_the_one_world_side_by_side_meet_the_far_end_as_ruled_at_each_part_with_item_v_and_KTensor_on_one_representation_per_part`
- `Theorems.Thm_APFPaper5_the_join_to_the_far_end_the_knock_is_the_carriers_i_near_side_numbers_are_phases_far_side_numbers_turn_the_carrier_and_together_they_make_every_matrix_of_it`
- `Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_clause_15_on_each_branch_line_of_the_tie_and_the_gap_line_reworded_on_the_authors_word`
- `Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_the_full_Choi_corner_at_every_two_places_and_the_gap_lines_worded_as_calls_37_to_43_read_them`
- `Theorems.Thm_APFRecord_the_one_theorem_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_each_of_Paper_5s_32_clauses_with_its_parts_or_its_named_gap`
- `Theorems.Thm_APFSib_a_score_on_a_joint_that_meets_the_hinges_conditions_gives_every_effect_of_the_joint_the_share_that_the_far_ends_trace_rule_is_proved_of_with_meetings_read_and_held`
- `Theorems.Thm_APFSib_a_symmetric_score_on_a_joint_that_the_common_quarter_turn_keeps_and_that_agrees_with_K1_on_pairs_read_together_gives_the_share_the_far_ends_trace_rule_is_proved_of`
- `Theorems.Thm_APFSib_a_tally_of_unit_ways_on_a_joint_scored_over_pairs_gives_the_joints_weight_and_a_table_that_scores_tallies_so_gives_the_share_the_far_ends_trace_rule_is_proved_of`
- `Theorems.Thm_APFSib_for_any_fragment_a_matrix_representation_of_its_effects_with_a_positive_unital_functional_for_each_state_gives_the_far_ends_sound_form_by_trace_duality`
- `Theorems.Thm_APFSib_for_any_fragment_states_positive_and_unital_on_the_operator_system_extend_to_all_matrices_so_K2s_clauses_11_and_12_on_one_complex_block_give_the_far_ends_sound_form`
- `Theorems.Thm_APFSib_for_the_one_world_where_the_carriers_share_a_parity_trees_come_near_every_measurement_on_rank_four_so_the_joint_meets_the_far_end_as_ruled_with_meetings_read_and_held`
- `Theorems.Thm_APFSib_the_complex_unit_of_the_builders_bridge_to_the_far_end_is_the_common_knock_its_reading_of_a_number_is_the_two_arms_and_that_unit_is_central_in_what_the_counts_generate`
- `Theorems.Thm_APFSib_the_far_ends_sound_form_asks_for_no_complex_theory_for_any_fragment_a_representation_by_real_symmetric_matrices_gives_items_i_to_iv`
- `Theorems.Thm_APFTarget_KProcess_as_typed_gives_its_unitary_closure_reading_and_the_strong_target_held_to_the_closure_reading_gives_the_far_end_as_ruled`
- `Theorems.Thm_APFTarget_the_complex_sound_form_gives_the_sound_form_and_makes_the_readout_algebra_complex_it_has_a_central_element_whose_square_is_minus_one`
- `Theorems.Thm_APFTarget_the_full_finite_quantum_model_meets_the_sound_target_and_the_saturation_K_and_a_fragment_of_one_state_and_one_effect_meets_the_sound_target_and_not_the_saturation_K`
- `Theorems.Thm_APFTarget_the_literal_saturation_K_gives_the_gaussian_rational_reading_which_gives_the_closure_reading_and_a_fragment_of_one_state_and_one_effect_fails_the_closure_reading`

## Open, and narrowed from V1.5 to V1.6

Research rows carried into the tree with V1.6, on the Seeker's original served trial and its K2 representation. No end of record imports them, and none changes the count. The open item on this page they bear on is reading a weight as a probability.

- **One exclusion and short lists (the Seeker's 313, rows 3571 and 3590 to 3608).** With each effect weighted alike on every measurement of at most three outcomes, one exclusion fixes the prepared state's score.
- **Two blocked controls fix a yes-or-no question (the Seeker's 315, rows 3633 to 3638 and 3642 to 3652).** After a repeatable stage the two successor effects are equal, and the aligned preparation reads 1/2, 1/4, 1/4. Every split a, 1 − a passes all paid feasibility checks; only a = 1/2 agrees with the next reading after a certain first outcome.
- **A certain first outcome (the Seeker's 316, rows 3658 and 3660 to 3673).** With one weight for each later effect across lists of up to three later outcomes, normalization, positivity and three blocked native controls give the ordinary reading after a certain first outcome, and the product rule at every successful paid input.
- **Still open:** why one weight serves an effect across lists. A list-dependent rival keeps every support and total, yet gives one question 3/4 on a two-outcome list and 1/2 on a three-outcome list, and the native direct screens alone form only two-outcome lists.

## Open, and narrowed since V1.6

The open item on this page is now sharper. On the fragment of held rings a share of whole bills obeys the trace rule (row 4344). **What is not given by any input is that an answer comes with a chance, and that its chance is its share.** The rows below are research, with no ruling and no change to the count.

- **The only numbers there can be (rows 4359, 4362 and 4391).** Numbers given to questions, or to the records of one apparatus, that meet stated conditions are the shares. The conditions are hypotheses.
- **Why a condition is needed.** No rule that goes by later shares and by names alone settles which answer comes (row 4393).
- **How often, from marks (rows 4397 to 4410).** Finitely many marks that run by themselves come round, so each answer read off them comes a fixed fraction of the time. One offered rule, on the list of a trial's own completed runs, makes that fraction the share. The rule is a reading, and is not ruled.
- **Controls beside it.** One trial's marks, run over and over, miss some string of answers (row 4404). By the offered rule an answer of share nought can still be the first to come (row 4416).
- **With every record kept, trials in a row are one trial (row 4420).** Over all the comings of its account the answers scatter as independent trials do. That the one record we have is a typical one is not shown.

## What this board does not claim

Everything here is proved in a supplied world, on the author's rulings and readings, which are taken as given and not derived. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged, by the author's ruling, only in the scopes of records 253, 255, 256, 257 and 258, on one fragment of held rings. Nothing is claimed of them for an arbitrary fragment.
