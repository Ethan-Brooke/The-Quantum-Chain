# Guide to the files

All files are in the folder [Lean](Lean). `QuantumChain.lean` imports every other file. When it is built, it goes through all their theorems and stops with an error if one of them depends on an axiom beyond the three that are standard in Lean.

The versions are fixed: Lean 4.33.1, and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.

## Where to begin

1. [TheFoundation.lean](Lean/TheFoundation.lean) states everything that is put in. It proves nothing. Together with [Paper50Statement.lean](Lean/Paper50Statement.lean), from which it takes some definitions, it can be read by itself.
2. [WhatStands.lean](Lean/WhatStands.lean) states the theorems about the occupant in full.
3. [TheNineteen.lean](Lean/TheNineteen.lean) states what is proved of the nineteen assumptions of Paper 13.

The statements use some definitions of other files. The table of [words](#words) below explains them, so that no proof has to be read in order to know what the theorems say. To check that they are true, run `lake build`.

## The files that connect the papers to the foundation

Each file begins with a description of what it proves. They build on one another in this order.

**Born's rule for the place at which a system is found**

| File | Content |
|---|---|
| `TheFoundation` | The calculus on rows, the definitions, and the statement about the occupant |
| `OneDrawing` | Rules by which one course is replaced by another, and the amplitudes that remain |
| `TheCalculusOnRows` | Each of these rules is a calculation. The amount of a set of answers |
| `AFiniteOccupant` | A finite occupant has relative frequencies |
| `ExactShares` | The squares are the only solution of a system of equations |
| `WhereItIsFound` | Born's rule, for an occupant with two properties |
| `AnOccupantForEveryList` | An occupant that performs a given list of courses |
| `Everything` | The occupant of the foundation has the two properties. A weaker reading of "everything" is not sufficient |
| `ThePageAsWritten` | The same for the foundation exactly as it is written. Such an occupant exists |

**Questions, and two systems**

| File | Content |
|---|---|
| `QuestionsAndStates` | Every question is a quantum measurement. Lüders' rule |
| `OneOfTwo` | Operations and questions on one of two systems, ideal questions, and a beam splitter that is traversed twice |

**Successive answers**

| File | Content |
|---|---|
| `TwoInARow` | An example with two successive answers, whose value no finite list determines exactly |
| `TheShareOfAPage` | The relative frequency of a set of answers |
| `WhatIsLeftTells` | When two drawings with equal amplitudes are equal |
| `WhatAStripShows` | The relative frequency of one further answer depends on the amplitudes only |
| `TheSameRow` | It depends on one row of the operation only |
| `TheRowsAddUp` | The relative frequencies of the rows of a complete system add up |
| `CombinationsOfRows`, `APartOfAStrip`, `WhateverIsDoneBetween` | A set of answers does not occur where its amplitude is zero |
| `AsNearAsYouLike` | Any number of successive answers, to arbitrary accuracy |

**Statements**

| File | Content |
|---|---|
| `WhatStands` | The theorems about the occupant, in full |
| `WhatCanBeAsked` | Which answers can be obtained: exactly the effects with rational entries |
| `WhatIsWrittenStays` | Records of an occupant |
| `WhatIsDoneIsAnAlgebra` | Comparison, pairs and copies |
| `TheNineteen` | The nineteen assumptions of Paper 13 |
| `EqualStrips` | Places with equal amounts occur equally often |
| `RepeatedTrials` | The successive trials of one occupant repeat. In an example they cannot both follow the squares and be independent |

## The files of the papers

These files are published with the papers and are the same here, byte for byte.

| Paper | Files | Guide |
|---|---|---|
| 50, *A Finite Foundation for Quantum Mechanics from Bits and Records* | 211 | [Guide](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics/blob/main/GUIDE.md) |
| 1, 5 and 13 of the [Admissibility Physics Framework](https://admissibilityphysics.com) | 43 | [Paper 1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction), [Paper 5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-Hilbert-Born), [Paper 13](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core) |

`Minimal.lean` is the corresponding last file of Paper 50.

## Words

The Lean names are short and partly informal. This table gives the corresponding terms.

| In the files | On these pages |
|---|---|
| strip | place; *ring* in the inputs |
| way | one alternative, with a place, a setting and the answers written on it |
| row, drawing | all alternatives of a run, side by side |
| page | a set of questions answered yes |
| course, `Course` | a run, followed by operations and questions; an experiment |
| `Proper` | each question has a name of its own, and no operation loses anything |
| `Left`, "nonzero total" | not everything cancels |
| `Fair L` | a list of proper courses with a nonzero total |
| `O.Again p` | the occupant performs the course `p` again and again |
| `O.Comes p i r` | the answer yes to the question `i` of `p` has the relative frequency `r` |
| `PageIs`, `FoundAmong` | the relative frequency of a set of answers, or of a group of places |
| `Sure P` | there is a finite list of courses such that `P` holds for every occupant that performs them again and again |
| `amount`, `total`, `shares` | the squares for one set of answers, their sum, and the Born share |
| `whole M` | the run `M`, with a question at every place |
| `NoLoss`, `NothingLost` | lossless: every squared norm is multiplied by the same positive number |
| `NotAll x` | not all amplitudes of the run `x` are zero |
| `Asking n m T`, `put A x` | a question with answers in `T`: `m` further places, a lossless operation, and a group of places for each answer; the run `x` with this question put to it |
| `Doing`, `allOf F x` | one operation, and several operations performed together on the run `x` |
| `kept grp g x` | the run that has only the settings of `x` at the places of the group `g` |
| `OnlyWhatItShows` | the first answer determines only what it shows, which is the ideal question of Paper 50 |
| `tally`, `There` | the amplitude at a place with a given page, and the presence of a way there |
| `Ok b k Y` | `b` is proper and not everything cancels, `Y` is one of its pages, and `k` is a new name |
