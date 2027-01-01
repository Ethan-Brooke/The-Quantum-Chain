# What each result depends on

This list orders the results of the repository by what they assume. The first column gives the number in the Technical Supplement of [Paper 50](https://doi.org/10.5281/zenodo.25729580) and, in parentheses, the number in the paper. In a column of Lean names, a number such as 14 stands for `Paper.theorem14`, and the [guide of Paper 50](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics/blob/main/GUIDE.md) says which file contains it.

| | |
|---|---|
| [1](#1-with-the-statement-about-the-occupant) | With the statement about the occupant |
| [2](#2-from-the-drawing-alone) | From the drawing alone |
| [3](#3-with-a-further-condition) | With a further condition |
| [4](#4-the-nineteen-assumptions-of-paper-13) | The nineteen assumptions of Paper 13 |
| [5](#5-readings-of-nature) | Readings of nature |
| [6](#6-what-is-absent) | What is absent |

## 1. With the statement about the occupant

These theorems assume the [foundation](THE_FOUNDATION.md), which is `AsWritten` in Lean, and no other premise about the world. Each has the following form: there is a finite list of courses, and the conclusion holds for every occupant that performs them again and again. All but three are stated in full in `WhatStands.lean`. The other three are `after_every_ideal_question` and `it_is_back_every_time` in `OneOfTwo.lean`, and `the_squares_leave_none` in `NoTraces.lean`. In Paper 50 the same theorems assume a condition on the runs, for example that they leave no trace.

| Paper 50 | Result | Here | In Paper 50 |
|---|---|---|---|
| S29 (11) | A lossless operation on one of two systems does not change how often an answer of the other occurs. Neither does a question whose answer is not used, if the question determines only what it shows | `one_of_two`, `one_of_two_is_asked` | 229, 371–375 |
| S40 (14) | **Born's rule for the place** at which a system is found | `born_for_where`, `born_for_finitely_many_runs` | 300, 324–331, 339, 390 |
| S43 | The same, stated for relative frequencies in a series | from the outset, since "how often" is a relative frequency here | 311, 340–341, 344 |
| S47 (14) | Born's rule for the place from the condition on the other places, in its three cases | `the_other_places`, `born_for_where` | 408–411 |
| S50 | The overlap of two superpositions, obtained from places alone | by the squares | 247, 380 |
| S51 | The relative frequency of an answer, for every question that is put by places | `every_question`, and by the squares | 196–197, 231, 316, 381–383 |
| S52 (16) | **Every question is a quantum measurement.** The relative frequencies with which a question identifies runs correctly, added over all runs, are at most the number of places | `every_question`, `no_question_tells_more` | 347–349 |
| S53 (17) | **The state after an answer:** Lüders' rule, for a pair of answers obtained from one question, if the first answer determines only what it shows. Such a question exists for every grouping and every later question | `after_an_answer`, `after_every_ideal_question` | 234–236, 384–387 |
| S48 | What must be known of a run is its amplitude | by the squares | 425, 427 |
| S41 | Two systems, and what their joint description states about one of them | by the squares | 319–320, 332–333 |
| S42 (15) | **One experiment:** a beam splitter that is traversed and then traversed in reverse | `it_is_back_every_time`, and by the squares | 334–337, 351–352 |

"By the squares" has the following meaning. The theorem of Paper 50 holds when the relative frequencies are the squares (`the_squares_leave_none`), and the foundation gives the squares for any finite number of runs at once (`born_for_finitely_many_runs`).

The following theorems are stated here and not in Paper 50.

| Result | In `WhatStands.lean` |
|---|---|
| For every finite list of courses with a nonzero total there is an occupant that performs them | `there_can_be_one` |
| Each answer has exactly one relative frequency | `how_often_exists` |
| The relative frequency of an answer does not depend on what is done and asked later | `whatever_is_asked_later` |
| **Any number of successive answers,** with any lossless operations between the questions, have the relative frequencies that the squares give, to arbitrary accuracy | `answers_in_a_row` |
| A set of answers does not occur at a place where its amplitude is zero, in any course | `never_where_nothing_is_left` |
| There is a course with two successive answers, `asked_twice`, whose value no finite list determines exactly | `and_not_exactly` |
| If "everything" says only that every state and every answer occurs, the squares do not follow | `the_word_is_needed` |

## 2. From the drawing alone

These theorems concern the calculus and the drawing. They contain no premise about an occupant, and none of them states how often an answer occurs. This was checked from the built files, for the full statement of each theorem and for all definitions on which it depends. S9 is stated of a device that retains nothing of the order of its signals, which is a property of the device.

| Paper 50 | Result | In Lean |
|---|---|---|
| S1 | The step of a pair of bits has four states and changes one bit at a time. No other rule has these properties | 1 |
| S2 | The step is the path along the edge of a band with one half twist | 3–4 |
| S3 | Which bit a step changes, and what a recorded bit determines | 99 |
| S4 (1) | No operation removes a record, and an operation that makes no record can be undone | 7–8, 49, 143–145 |
| S5 | The number of configurations that a set of records permits, and the cost of a record | 9–11 |
| S6 | The comparison of two configurations is a count of records | 13 |
| S7 (2) | **Amplitudes.** A process is a unitary matrix, and the count is an inner product | 14, 146–148 |
| S8 (3) | **The quarter turn** is determined by the comparison at four settings | 15 |
| S9 (4) | What a coherent run can reveal is its amplitude. This is stated of a device that retains nothing of the order of its signals | 100–104, 118, 149 |
| S10 | The addition of amplitudes as a difference of two counts | 43, 106 |
| S11 | When two lists of moments cannot be distinguished | 18, 47, 107 |
| S12 (5) | **Superposition** as a run of one system | 67–68, 105 |
| S13 | Superpositions evolve linearly | 16 |
| S14 | A superposition of runs as one comparison on copies | 17, 66 |
| S15 | What can be found by an observer who cannot distinguish the alternatives | 51–58 |
| S16 | The question to which group a place belongs, and projections | 61–62, 69 |
| S17 | Every coherent sum is part of a lossless operation | 46 |
| S18 | The squared norm is the only weight that is additive and conserved | 19 |
| S19 | States and operations as density matrices and Kraus maps | 20 |
| S20 (6) | **Every state, measurement and channel** of finite dimension, to arbitrary accuracy | 21 |
| S21 | The strips, bits and records that this requires | 77–78 |
| S22 (7) | **Successive operations** in one run, with no record between them | 208–215 |
| S23 (8) | Inner product, unitary operations, and the absence of cloning | 22 |
| S24 (9) | **Why pairs of bits.** Machines with four properties consist of strips | 23, 392 |
| S25 | None of the four properties can be omitted | 24, 393–394 |
| S26 | Two strips, and the cost of a record | 25 |
| S27 (10) | **The tensor product.** Two parts of one system whose operations commute, with a common quarter turn | 26 |
| S28 (10) | Two systems with separate references | 92–93, 108, 398 |
| S30 (12) | **Bell's comparison,** except for its last part, which is in Section 3 | 27, first five parts |
| S31 (13) | **Entanglement** does not arise from separate operations and questions | 248–254, 281 |
| S32 (13) | It arises from a step of both systems together | 255–261, 283 |
| S33 (13) | A marker that is made to indicate the alternative | 262–265 |
| S34 | One record for each answer | 28 |
| S35 | A pointer makes one record, and the record remains | 29 |
| S36 | When a later operation leaves the ratios unchanged | 70 |
| S38 | There is an apparatus whose conditions are divided as the weights require. Every sequence of outcomes with positive weights results from some order of its conditions, and hence the model alone does not determine Born's rule | 30, 71–75 |
| S58 (20) | **Later** is an order, and where nothing is recorded there is a way back | 32–33 |
| S59 (20) | **Duration:** the number of new records | 34 |
| S60 | Clocks | 35–36 |
| S61 | A history in one system that contains a clock | 37 |
| S62 | The elements of the preceding theorems in one run | 38 |
| S63 | A system that can move in more than one way has two strips at each place | 39 |
| S64 | Its velocity at long wavelength | 40 |
| S65 (21) | **At most three directions** are distinguished by these two strips | 41, 48 |
| S66 | The places form a grid, if they are reached by answers | 42 |
| S67 (22) | **Links** with four values, and the crossings that preserve the balance | 267–269 |
| S68 (22) | The product around a closed path | 270–273 |
| S69 (22) | Gauss's law | 274–277 |
| S70 (22) | A crossing changes the flux by one unit | 278–280 |
| S71 | The calculus of the mark has two values | 2 |
| S72 | The strips drawn in marks | 174–176 |

The twenty results of version 1.9, and the nine sentences of its premise B06, are proved of the drawing in `NothingLeftOut.lean`. K1 to K5 and the closing theorem are `the_six_and_the_nine`, the other fourteen are `the_fourteen`, and `on_a_page_with_a_mover_for_each_two` states all of them together.

## 3. With a further condition

Each of these theorems contains a condition that is not obtained from the foundation. They are true as they are stated, and no other result of this list uses the condition. The two Lean names in the third column are in `EqualStrips.lean` and `RepeatedTrials.lean`.

| Paper 50 | Result | Condition | In Lean |
|---|---|---|---|
| S30 (12) | Bell's comparison, last part: (e) in the paper, (f) in the supplement | outcomes that leave the same state behind occur equally often | 27, last part; 376 |
| S37 (18) | Born's rule for recorded outcomes | the same. It is a second route, and the condition is equivalent to the rule | 63, 354–359, 370, 416–418 |
| S39 | The same, from an apparatus | its conditions occur equally often | 76, 312–313 |
| S44 | Why the conditions of an apparatus can occur equally often | they are determined by the place at which a system is found. If the amounts of all places are equal, each place occurs equally often for an occupant that performs a certain finite list, and a condition that `k` of `n` places indicate has the relative frequency `k/n` (`equal_strips`). Conditions therefore occur equally often if each is indicated by the same number of places | 342–343 |
| S45 | **Answers of repeated trials are independent** | the trials behave like systems prepared apart. *This is not shown.* In an example the successive trials of one occupant, always read in the same way, cannot both follow the squares and be independent (`visits_are_not_independent`) | 292, 377–378 |
| S46 (19) | How one device that is used repeatedly can be tested | none: the theorem states when the test is conclusive, and only then | 346, 353 |
| S49 | A multiple of the square plus a multiple of the number of moments, and nothing else | a measure that is conserved at a half-silvered mirror | 413–415 |
| S54 | The form of a question | Sorkin's rule: ways contribute singly and in pairs | 111, 113, 120–125 |
| S55 | The weights from pairs | the same | 126–130, 154, 172–173 |
| S56 | The hypotheses of these theorems are needed | examples | 94–95, 114–117, 119, 137–138, 140, 150–151 |
| S57 | What Sorkin's rule does not imply | examples | 131–136, 139, 141–142, 152, 155–157, 170–171 |

## 4. The nineteen assumptions of Paper 13

[Paper 13](https://doi.org/10.5281/zenodo.18361446) collects nineteen assumptions, from which Papers 1, 5 and 13 obtain their theorems. `TheNineteen.lean` proves them, in the definitions of Paper 13, for the objects that the table names. No single occupant is shown to satisfy all nineteen for its own steps and with exact values.

| | | For what it is proved | In the form of Paper 13 |
|---|---|---|---|
| R1 | Budget | The strips; the number of questions answered yes on the page of the occupant, since the occupant is finite | Yes |
| R2 | Smallest cost | The same, **if the cost is the number of records** | For this cost. That a record costs energy is not shown |
| R3 | Persistence | The strips; a course, however it continues | **During a course.** Over all steps of the occupant it holds only if its page is constant (`not_for_ever`). An answer that was once absent is absent again later (`absent_again`) |
| R4 | Return | The strips; the occupant, which returns to every state | Yes |
| C1 to C4 | Comparison | Formal sums of configurations, compared by counting records, and the algebra of the processes. The quarter turn is one step of every strip | Yes |
| E1, E3, E4 | Negations, sums, sufficiency | The answers that can be obtained. They are exactly the effects with rational entries (`exactly`) | Yes |
| E2 | Fractions | The same | **Exactly for every rational fraction. To arbitrary accuracy for every real one, and some are not obtained exactly** (`not_every_part`) |
| P1 | Additive chances | The formula for the relative frequency, on all effects. For each run and question there is a finite list of courses, and every occupant that performs them again and again gives the answers as often as the formula states. It depends on the matrix of the answer and not on the question | Yes, for the formula |
| P2, P3 | Names, division | The relative frequency at each place, again for a finite list of courses | For the amplitudes that runs have |
| D1 to D3 | Pairs | Operations on the two parts of one system with a strip for each pair | Yes. That two systems in nature, prepared apart, form such a pair is an assumption |
| K | Copies | The map that leads to the state after an answer | Yes |

Two consequences are stated in the same file. The operators are complex matrices, where `i` is not assumed (`so_complex_matrices`), and after a run there is one density matrix for all answers (`so_one_density_matrix`).

## 5. Readings of nature

The theorems of this section are proved of the drawing. To apply them to nature requires the assumption in the second column.

| Result | Assumption |
|---|---|
| S65, S66: three directions of space | The directions of space are exactly those that the smallest moving system distinguishes. For the grid: places are reached by answers |
| S67 to S70: links as a field | A link between two places in nature is a system with four positions |
| S32: the origin of entanglement between two systems | Some step acts on both |
| S59: duration | Every new record takes the same time |
| S27, and D1 to D3: two systems as one | The two parts are described with one strip for each pair. That both turn in the same direction is part of the definition of a system |

## 6. What is absent

- The independence of repeated trials (S45).
- Distance, energy and masses, and links with more than four values.
- A second law, and records that are made and then last forever.
- The count of the kinds of particle states in [Paper 2](https://doi.org/10.5281/zenodo.18439274). Its Lean files are connected to Papers 1 and 5, and not to this foundation.
