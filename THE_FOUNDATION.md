# The foundation

This page states everything that is put in: a calculus, the meanings of eight words, and one statement about the world. The same content is written in Lean in [TheFoundation.lean](Lean/TheFoundation.lean).

> **The occupant is everything. There is only one, and it is finite.**

The sentences in the second column of the two tables are quoted from the inputs, revision 2026-12-31.1 ([Inputs](Inputs)). They speak of *rings*. In the papers and in the Lean files a ring is called a *strip*, after the Möbius strip whose edge it follows.

## The calculus

The calculus is that of G. Spencer-Brown's *Laws of Form*. It says nothing of the world. Four of its laws are used throughout.

| | In the calculus | On a drawing |
|---|---|---|
| 1 | A call made again is the call. | `calling` in `TheMark.lean`, for the mark. It is not applied to rows |
| 2 | A crossing made again is no crossing. | A way that is present is unchanged when the same way is added once all the way round: `Calc.crossing` |
| 3 | Equals may be put for equals. | `Calc.side` |
| 4 | Marks side by side stand in no order. | `Calc.order` |

Note that law 1 does not apply to ways side by side. Two equal ways are two ways, and their contributions add.

## The eight words

| Word | Meaning | In Lean |
|---|---|---|
| **The ring** | A ring is two pairs of marks that hold one another, with one twist. It has two outputs. Its step takes it to the next of four settings. Two steps cross both outputs, and two more cross them again. | `State`, `next` in `Paper50Statement.lean`; drawn in `DrawnWhole.lean` |
| **A system** | A system is finitely many rings of the occupant, all wired the same way round. One of them is the reference, and the others are read against it. | the number `n` of strips |
| **A run** | A run is a row of ways, side by side. A way is at a ring, at one of its settings. To step a ring or to exchange two is done to each way of the row. Once more all the way round is no difference, for a crossing made again is no crossing. | `Moments`, `Way`, `Row`, `moveWay`, `Calc` |
| **A question** | The question is whether it is here. It is drawn on each way: yes is written on a way that is here. A question that is put is answered, and the answer is that of a way that is drawn. When several are put, their answers together are those of one way. | `askWay`, `AsWritten.question` |
| **A record** | An answer is written down, and what is written stays. | `Way.yes`, `Occupant.page` |
| **One thing** | Two things are the same when the calculus makes their drawings equal. | `SameDrawing` |
| **How often** | Of the times that it does a thing, the part with that answer. | `Occupant.Comes` |
| **Everything** | Nothing is left out. How the occupant stands and what it does next are two things about it, and each goes with each: every pair of the two comes, once in a round. How it stands tells every answer that it has had. What it does next tells which course it does. | `AsWritten.every`, `AsWritten.pairs` |

*What is written stays* is said of a course. Whatever is done and asked afterwards in the same course, the answer remains on the page (`what_is_written_stays`). It is not said of all steps of the occupant. Every state of the occupant occurs again, and an answer that was absent in one state is therefore absent again later (`absent_again`).

*Finite* means that the occupant has finitely many states, and *only one* that one rule leads from each state to the next (`Occupant`).

## "Everything", stated exactly

A *course* is a run, followed by operations and questions in any order. It is *proper* if each question has a name of its own and no operation loses anything.

Every state of the occupant recurs. Consider any course *b*, and all states in which the occupant performs a proper, recurring course that begins with *b*. Then there are two finite sets *R* and *N* with the following property.

- The states correspond one to one to the pairs of an element of *R* and an element of *N*.
- The element of *R* determines the answers that have been given to the questions of *b*.
- The element of *N* determines which continuation of *b* is performed, where equal drawings count as one.

The sets may depend on *b*. "What it does next" refers to the course in the given state, and not to the next state in time.

## What each part contributes

| From | Follows | Theorem |
|---|---|---|
| finite, and one rule | Every answer has a relative frequency. | `how_often_exists` |
| everything | What is asked later does not change how often an answer occurs. | `whatever_is_asked_later` |
| the calculus, and the last line | What happens among the other places makes no difference here. | `the_other_places` |
| this, and that the system is found at one place | Born's rule for the place at which the system is found. | `born_for_where` |

The other theorems about the occupant are in [WhatStands.lean](Lean/WhatStands.lean), and [the list](THE_LIST.md) orders all of them.

## What is chosen

The following is chosen, and it does not follow from anything more basic here:

- how a system and a question are drawn;
- what "everything" means;
- that the law of crossing applies to a run;
- that the same thing is the same drawing;
- that the occupant performs enough: the theorems concern the courses that it performs again and again;
- that a physical system is such a drawing.

It is not shown that the statement and the eight definitions amount to a single premise.

## That the foundation can be satisfied

For every finite list of proper courses in which not everything cancels, the files construct an occupant that satisfies the foundation and performs all of them (`there_can_be_one`). The assumptions are therefore consistent. Courses in which everything cancels can be written down as well. The files give four such courses, and no occupant of the foundation performs all four again and again (`one_would_be_one_and_a_half`).
