# The Quantum Chain

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25022021.svg)](https://doi.org/10.5281/zenodo.25022021)

*Version 2.0. Quantum mechanics of finite systems from a calculus, eight definitions and one statement about the world. The proofs are checked in Lean 4.*

The Quantum Chain is part of a structural realist program in the foundations of physics. It asks how little has to be assumed in order to obtain quantum mechanics. This version assumes a calculus, in which a physical system is drawn, and one statement:

> **The occupant is everything. There is only one, and it is finite.**

We call the one thing of which the world consists the *occupant*. Every system is a part of it. Each word of the statement has a definition, and the definitions carry much of the content. [The foundation](THE_FOUNDATION.md) gives all of them, in words and in Lean.

The calculus is that of G. Spencer-Brown's *Laws of Form* (1969). It has a single sign, the mark, which draws a distinction. To cross the boundary and cross it again is as if it had never been crossed.

## What a system is

The smallest system is a pair of bits. At each step the two bits change places, and one of them is reversed on the way. After two steps both are reversed, and after four the pair is as it was. This is the path along the edge of a Möbius strip, and it is also what multiplication by the square root of minus one does to a number. Louis Kauffman identified the step of such a cycle with this number ([Kauffman 2014](https://arxiv.org/abs/1406.1929)).

A system consists of several such strips, which are its possible places. While nothing is recorded, a system passes through many configurations, and the contributions of all of them remain in the drawing. A question asks whether the system is at a given place, and its answer is a record.

## What the word "everything" says

Nothing is left out. At any moment, two things can be said of the occupant: how it stands, with the answers that have been given, and what it does next. The statement says that each of the two occurs with each, equally often. The answers that have been given are therefore independent of the question that is asked next.

This is the only place where a statement about relative frequencies enters. It does not mention amplitudes or squares.

## What follows

All of this concerns systems with finitely many places. Each result is a theorem in Lean, and [the list](THE_LIST.md) says for every result what it depends on.

**From the calculus and the drawing alone,** without any statement about the occupant:

- complex amplitudes, where the number *i* is one step of every strip;
- superposition, and operations as unitary matrices;
- the tensor product for two systems that are described together, with one place for each pair, and with it entanglement and Bell's comparison;
- every state, every measurement and every process of finite-dimensional quantum theory, to arbitrary accuracy.

**With the statement about the occupant:**

| Result | Accuracy |
|---|---|
| Every answer has a relative frequency | exact |
| What is asked later does not change how often the first answer occurs | exact |
| **Born's rule for the place at which a system is found** | exact |
| Every question is a quantum measurement | exact |
| Lüders' rule for the state after an answer, if one question gives both answers and the first determines only what it shows | exact |
| Any number of questions, one after another, with any lossless operations between them | to arbitrary accuracy |
| A lossless operation on one of two systems does not change how often an answer of the other occurs | exact |

Most of these theorems have the following form. *There is a finite list of experiments. Every occupant that performs them again and again shows the stated relative frequencies.* For every such list there is an occupant that performs it. We do not show that a single occupant performs all experiments.

For questions that are put one after another, this form does not give the exact value in general. The files contain an example with two questions, and a proof that no finite list determines its value exactly.

## Why the square

An example shows how the square arises. A system has two places. The amplitude at the first is 1, and the amplitude at the second is 2.

1. The second place is divided among four places, while nothing is done at the first. An operation that loses nothing preserves the sum of the squares, up to a common factor, so that 2² = 4 becomes four amplitudes of 1.
2. What happens among the other places makes no difference to how often the system is found at the first. This is a theorem here. It follows from the calculus and from the word "everything".
3. There are now five places with equal amplitudes. For each of them the rest is the same: four places with the amplitude 1. By step 2 the system is therefore found equally often at each. It is found at exactly one of them, and so the five relative frequencies add up to one.

The system is therefore found at the first place one time in five, and at the second four times in five. To count the ways that lead to each place would give one third and two thirds. This is an explanation. The proof for every run is in [ExactShares.lean](Lean/ExactShares.lean) and [WhereItIsFound.lean](Lean/WhereItIsFound.lean).

The strong reading of "everything" is needed. If it only said that every state and every answer occurs, the square would not follow. The files contain an occupant with this weaker property that is found at the first place half of the time.

[Paper 50](https://doi.org/10.5281/zenodo.25728551) assumes the condition of step 2. Here it follows from the statement about the occupant. Without such a condition or statement the drawing alone does not determine Born's rule, and this remains a theorem.

## What is put in, and what is not shown

The statement and the eight definitions are assumptions. One of their clauses is that the law of crossing applies to the ways of a run, so that ways can cancel. We have not shown that together they amount to a single premise. That a physical system is such a drawing, and that the world is such an occupant, are questions for experiment.

The following is not shown:

- **Independence of repeated trials.** That many trials behave like many systems prepared apart. The successive trials of one finite occupant, always read in the same way, repeat after a finite number of them. We prove for an example that they cannot both follow the squares and be independent.
- **Permanence of records.** A record remains for as long as the experiment in which it was made continues. Every state of the occupant occurs again, including the states in which the record had not yet been made. A record that is made at some time therefore does not last forever. No second law is obtained.
- **Distance, energy, masses and forces.** The links between places have four possible values, and no law of force is obtained.

Some results apply to nature only if nature is read in a certain way: three directions of space, links as a field, the duration of a record, the description of two systems as one with a place for each pair, and a step that acts on both as the origin of their entanglement. [The list](THE_LIST.md) names each such reading.

## What is in this repository

| | |
|---|---|
| [THE_FOUNDATION.md](THE_FOUNDATION.md) | The calculus, the statement and the eight definitions |
| [THE_LIST.md](THE_LIST.md) | What each result depends on |
| [GUIDE.md](GUIDE.md) | Which file contains what |
| [Lean](Lean) | 283 files: 211 of [Paper 50](https://doi.org/10.5281/zenodo.25728551), 43 of Papers 1, 5 and 13, and 29 that connect them to the foundation |
| [Inputs](Inputs) | The file in which the assumptions are recorded, with its history |

Two files are a good beginning. [TheFoundation.lean](Lean/TheFoundation.lean) states everything that is put in, and [WhatStands.lean](Lean/WhatStands.lean) states the theorems about the occupant in full.

## Checking the proofs

1. Install Lean, following the instructions at [lean-lang.org/install](https://lean-lang.org/install/). The file `lean-toolchain` selects the version.
2. Download this repository and open a terminal in its folder.
3. Run two commands:

```
lake exe cache get
lake build
```

The first command fetches Mathlib, the library of mathematics on which the proofs rest. The second checks every proof. With Mathlib in place, this took 21 minutes on a Linux machine with two cores. One file needs 4.6 GB of memory. The output should contain this statement:

```
6061 theorems in 282 files, none outside the three standard axioms
```

The statement comes from the last file, `QuantumChain.lean`, which goes through all the others. The three axioms are those on which ordinary mathematics in Lean rests. If a proof had a gap or used another axiom, the build would stop with an error.

Lean verifies that each theorem follows from its definitions and hypotheses. It does not verify that a definition describes the world, or that the words on these pages say the same as the Lean text. For this we rely on reading.

## Version 1.9

Version 1.9 treats one drawn example, with the five stages K1 to K5 of Paper 5. It remains available on the branch [`main`](https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main), with its [map](https://ethan-brooke.github.io/The-Quantum-Chain/) and its [DOI](https://doi.org/10.5281/zenodo.25621419).

## Authorship

The ideas, the questions and the interpretations are Ethan S. Brooke's. The Lean files, most of the proofs and most of the text on these pages were written by the language models Claude (Anthropic) and Codex (OpenAI) under his direction, in several sessions that checked one another's results.

No outside expert has reviewed this work. Corrections and questions are welcome at brooke.ethan@gmail.com, or as an [issue](https://github.com/Ethan-Brooke/The-Quantum-Chain/issues).

The files are under the [Apache License 2.0](LICENSE).
