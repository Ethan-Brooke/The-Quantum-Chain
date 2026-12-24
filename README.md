# The Quantum Chain

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25022021.svg)](https://doi.org/10.5281/zenodo.25022021)

**Website: [ethan-brooke.github.io/The-Quantum-Chain](https://ethan-brooke.github.io/The-Quantum-Chain/)**, the chain as an explorable map, with twenty-four theorem cards. Each card opens into its physics and its math step by step, and names its Lean theorem.

## Overview

Quantum theory is usually taken as given. States are vectors, observables are operators, the numbers are complex, and probabilities come from the trace rule. This repository asks how much of that can be proved instead of assumed. It starts from a short list of stated premises about what a finite physical context can hold and record, and it works in Lean 4, where every step is checked by machine.

The chain follows Paper 5 of the Admissibility Physics Framework (APF), which sets out what a quantum theory has to supply, in five stages and a closing theorem.

| Stage | What it supplies | In standard terms |
|---|---|---|
| **K1**, the score | a number for each pairing of a preparation with a test | an ordered bilinear pairing, faithful, with a nonnegative diagonal |
| **K2**, the readout algebra | what can be read, and when two readings are the same | the algebra of observables |
| **K3**, the quarter turn | a step whose square turns every sign | the complex unit *i*; the algebra is complex |
| **K4**, two systems together | how two members of one context are read together | the tensor product |
| **K5**, the Choi corner | which processes stay sound on part of a larger whole | complete positivity |
| **The closing theorem** | states, effects, measurements and processes, with the rule that reads one against another | the trace form, tr(ρE) |

### Where it stands (24 December 2026, release V1.8)

**All five stages and the closing theorem are proved together on one example.** The example is built from Spencer-Brown's eight-mark modulators, from *Laws of Form*. They start settled and stand side by side, with one of them as the reference, and a fixed list of their outputs is read. On that example every proof is complete, with no `sorry`, on Lean's three standard axioms or fewer.

**They stand on two premises and one calculus.** On 8 December the chain's ends stood on 39 of the author's calls. At release V1.7, on 22 December, they stood on 13 premises. Today they stand on 2. The 39 are not counted quite like the other two: the inputs have been counted in since 9 December, and readings of Paper 5's clauses have been listed apart since 16 December. Since V1.7 a premise has left the count only when no end reaches it, by its statement or by its proof, and only after the project's Auditor had checked the count. The Auditor is a seat of this project, separate from the one that builds the tree, and not an outside reviewer. The two are:

1. **B06.** An actual occupant carries an irreducibly joint family. One complete protocol in its original class can serve the whole family from an original input within capacity. The process pays the context's fixed positive price once for each distinct record it keeps, and nothing else. (This is a short description; the full sentence is in [FOUNDATION_INPUTS](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/master-ledger/Inputs/FOUNDATION_INPUTS.json).)
2. **Record 193.** A hold of a context rearranges the listed outputs of its held rings, each turned over or not, and respects the common knock.

The calculus is Spencer-Brown's *Laws of Form*. It is the language the premises are written in, and it is shown beside the count and not counted.

### What is not shown

The chain is not yet a derivation of quantum mechanics, and this page should not be read as one. Four things stand between.

- **Probability.** The closing theorem gives the trace rule's form as a share of whole bills: what a question is paid, out of what all its answers are paid. That an answer comes with a chance, and that its chance is its share, is not proved. **The Born rule is not derived.**
- **Generality.** The proofs are of one example that we build. That every physical context, or every link, has its form is not claimed. Paper 5's stages for an arbitrary fragment of the world, and its closing theorem from its own premises, are not proved.
- **Systems prepared apart.** "Two systems" here are two members of one context. Two things prepared separately and then brought together are outside the claim.
- **The premises, and how the count fell.** B06 is an input. Record 193 is the author's ruling, recorded with his words and the time, and it is not derived. The count fell mostly by narrowing the setting and replacing earlier results. The last step, on 24 December, is of that kind: the claim that a context is held rings left the count because the results are now said of the example, where it is proved, and not of every context. In some cases a proof supplied what had been assumed: the three ends that used "objects no record tells apart are one" are now proved on held rings, and Paper 5's carrier is proved to be made of the occupant's raw forms. Paper 5 is written in words, and Lean needs exact statements. Twenty-nine notes record how each unclear phrase was taken, or what the example is. For instance, "two systems" means two members of one context. These notes are not assumptions about the world, so they are not counted, but they do limit what is proved. The Auditor checked them against Paper 5, and they are listed with the count.

### How this was made

This work is a collaboration between one person and several AI systems.

**Ethan Brooke is the author.** The framework and the questions are his. He decides what each idea means, which results count and in what scope, and what is released. His rulings are recorded with his words and the date. He is responsible for the claims.

**The AI systems are sessions of Claude (Anthropic) and Codex (OpenAI).** Each has a set job, such as proving, checking, building the tree or drawing. They wrote the Lean code and most of the text, including this section. They also proposed many of the definitions, proof routes and wordings, some of them in the premises. The author accepted, changed or rejected them.

**What checks the work.** Lean checks every proof, whoever wrote it. It does not check that a statement means what the words around it say, or that a premise is true of the world. For that we rely on the author, and on AI sessions checking each other. This is weaker than outside review. AI systems can share blind spots, and they have made mistakes here. Those we found are corrected in the project's records.

**No outside expert has reviewed this work yet.** Questions are welcome, and so are corrections. Please write to Ethan Brooke at brooke.ethan@gmail.com, or open an issue on [GitHub](https://github.com/Ethan-Brooke/The-Quantum-Chain/issues).

## Status, read before anything else

- **Every theorem is proved as stated, with no sorry,** on Lean's standard axioms (propext, Classical.choice, Quot.sound) or fewer. Each board's audit (below) shows this for every theorem in its chain.
- **The chain is proved in a supplied world,** on the author's rulings, readings and inputs. At the builder's BASIS version 79 (24 December 2026), 2 inputs and the calculus stand behind the chain's twenty ends of record: B06 and record 193. Twenty-nine statement readings are disclosed and not counted, and no item is open. At release V1.7 the number was 13; [the Calls page](Boards/Calls) gives each step and what it gave up.
- **K1 to K5 are discharged on one fragment, and only there.** On one fragment of held rings of the rebuilt occupant, each of Paper 5's K1 to K5 is proved, and the author ruled each discharged in the scope the Auditor gave (records 253, 255, 256, 257 and 258). The six items of Paper 5's closing theorem are proved together on the same fragment, on four readings (record 259). Its item (iv) is about shares of whole bills. That an answer comes with a chance, or that its chance is its share, is not proved. The scopes are on [the Calls page](Boards/Calls). Since V1.7 these ends are restated: K1 and K3 in forms, K2 with its carrier said, and K4, K5 and the closing theorem with the rule for what follows a kept record left open, all with a family scored by its members' own scores added up, and all said of the one example drawn in modulators ([row 5615](https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/Chain/Theorems/Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_are_Spencer_Browns_modulators_started_settled_side_by_side.lean), record 278). The discharges name the earlier rows, which stay in the tree.
- **The tree is the master's to row 5617.** Release V1.8 adds rows 4421 to 5617, the new ends among them, carried byte for byte. Row 549's file is left out because it raises a recursion limit; row 878, its successor, is in. Most of the added rows are research rows: they stand under no end. The working tree goes on, row by row, on the [`master-ledger`](https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/master-ledger) branch. The Calls board imports every end of record; the other four boards' file lists and audits are those of V1.7, and come out the same on this tree.
- **The two premises are taken as given.** B06 is a sentence of FOUNDATION_INPUTS (revision 2026-12-21.3), and record 193 is the author's ruling. Neither is derived. Nor do the ends follow from the two alone: the calculus, the twenty-nine readings and the choice of the example stand beside them.
- **What this repository does not claim:** that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. Nor that K1 to K5 are discharged for an arbitrary fragment, or anywhere outside those five scopes. Nor that two systems prepared apart compose as quantum theory says: that has been outside the claim since record 266.

Each file's header carries its own `status`, `source` and `statement`. They say what was proved, on what, and what was not.

## Gauge content, plainly

What the tree carries of gauge form is abelian, and no more. The first point below is as at V1.7. Since BASIS 73 the circle's end needs no premise on links, and since BASIS 79 its links are read as the settled modulators they carry (row 5616). Row 933 stays in the tree as a theorem, and J3 is no longer counted.

- **Links carry Gaussian integers.** Read as the number of the ways it carries, a link acts as that number: crossing it multiplies by it (record 191, row 933). With J3 (some link carries ways both of whose sides survive in unequal amounts), the turns that runs carry come near every point of the circle (row 933). So the group these ends reach is the circle's, U(1), abelian, approached by the turns of Gaussian integers. The knock is its quarter turn, i.
- **A change of frame is local and abelian.** Each place is knocked its own number of times, and each link is turned by the difference of the counts at its ends. A field in step stays in step (rows 423 and 424), and a loop's number is unchanged (row 541).
- **Flux closure.** For quarter-turn links, the loop counts leaving a unit cube add to nought (row 490). It is checked on the supplied tube form, a world of record for the check, not a stage the chain has reached.
- **The ring algebra is not a gauge group.** The knocks and heading turns of n held rings generate every complex map on them (row 752). That algebra does not commute, but it acts on the rings of one context. No link carries it.
- **Not in the tree:** a non-abelian gauge group on links; a link carrying a value that does not commute; any dynamics of a gauge field (no action, no field equation); any derivation of a gauge symmetry from the premises.
- **What the ends of record reach:** the circle's end on links drawn in modulators (row 5616), and the complex maps on rings (row 752). Rows 421 to 424, 490 and 541 are in the tree, but no end of record imports them.

## The chain

Paper 5 sets out what a quantum theory has to supply, in five stages and a target. Each stage is a set of clauses, K1 to K5, and the target is the "far end": effects, states and the trace rule. The diagram shows how each stage stands in this repository. An arrow leads from what is used to what is shown. At the top is what is taken as given. Below it is the one example, where all five stages and the closing theorem are proved together. Then come the same stages for any fragment of the world, and the older tube-form world. A dashed arrow is a reading, or holds only for one site. A dashed line with no arrowhead marks a step that has not been done.

**Go to a stage:** [K1 · K2](Boards/K1K2) · [K3 chain](Boards/K3Chain) · [K4](Boards/K4) · [K5 and the far end](Boards/Map) · [The calls](Boards/Calls)

```mermaid
flowchart TD
    CALLS["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Calls'>Two premises and one calculus</a></b><br/>B06 · record 193 · Laws of Form<br/>behind the chain's ends of record (BASIS 79)"]

    subgraph ONE["On one example, drawn in Spencer-Brown's modulators"]
        direction LR
        E1["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K1K2'>K1 · the score</a></b>"]
        E2["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K1K2'>K2 · the readout<br/>algebra</a></b>"]
        E3["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K3Chain'>K3 · the quarter<br/>turn</a></b>"]
        E4["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K4'>K4 · two members<br/>of one context</a></b>"]
        E5["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Map'>K5 · the Choi<br/>corner</a></b>"]
        E6["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Map'>The closing theorem</a></b><br/>states, effects and processes, with<br/>the trace form as a share of whole bills"]
        E1 --> E2 --> E3 --> E4 --> E5 --> E6
    end

    subgraph ANY["For any fragment of the world"]
        direction LR
        K1["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K1K2'>K1 · the score</a></b><br/>a bilinear form on<br/>pairs of outcomes"]
        K2["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K1K2'>K2 · the readout<br/>algebra</a></b><br/>words modulo<br/>a congruence"]
        K3["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K3Chain'>K3 · the quarter<br/>turn</a></b><br/>J² = −1, for one<br/>site's algebra"]
        K4["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K4'>K4 · two systems<br/>together</a></b><br/>the tensor product"]
        K5["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Map'>K5 · the Choi<br/>corner</a></b><br/>complete positivity"]
        FEG["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Map'>The far end</a></b><br/>effects, states and<br/>the trace rule"]
        K1 --> K2 --> K3 -.- K4 -.- K5 -.- FEG
    end

    subgraph TUBE["In the tube-form world, an older model"]
        direction LR
        WR["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K4'>The world of record (W-04)</a></b><br/>on records 134–138"]
        W["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K4'>The tube-form world</a></b><br/>a cubic lattice with<br/>ℤ₄ gauge links"]
        K3C["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/K3Chain'>The K3 chain</a></b><br/>from the re-entering mark<br/>to the complex unit"]
        ASM["<b><a href='https://github.com/Ethan-Brooke/The-Quantum-Chain/tree/main/Boards/Map'>The assembly theorem</a></b><br/>from the mark to the far end<br/>as ruled, at every situation"]
        WR -. "picks this world" .-> W --> ASM
        K3C -. "meet at the complex unit" .-> ASM
    end

    BORN["<b>Probability</b><br/>that an answer comes with a chance,<br/>and that its chance is its share"]

    CALLS --> ONE
    ONE -.- |"not done"| BORN
    ONE -.- |"not done: from the one example<br/>to any fragment"| ANY
    ANY ~~~ TUBE

    classDef proved fill:#d9f2d9,stroke:#2e7d32,stroke-width:2px,color:#0b2e0b;
    classDef onrulings fill:#d6e6fb,stroke:#1f5fa8,stroke-width:2px,color:#0b1f3a;
    classDef rulings fill:#fff3c4,stroke:#b38600,stroke-width:2px,color:#3a2e00;
    classDef open fill:#fbd9d9,stroke:#b3261e,stroke-width:2px,color:#3a0b0b;
    class K1,K2,K3,W,ASM proved;
    class E1,E2,E3,E4,E5,E6,K3C,WR onrulings;
    class CALLS rulings;
    class K4,K5,FEG,BORN open;
```

**Go to a stage:** [K1 · K2](Boards/K1K2) · [K3 chain](Boards/K3Chain) · [K4](Boards/K4) · [K5 and the far end](Boards/Map) · [The calls](Boards/Calls)

| | Colour | Meaning |
|---|---|---|
| 🟩 | green | **Proved in Lean**, as stated, with nothing left open. Each box says its scope: any fragment of the world, or the one tube-form world. Any hypotheses it takes are named in the statement. |
| 🟦 | blue | **Proved in Lean, standing on the author's rulings**: the proof is complete, but what it shows holds because of rulings and readings the count behind the ends lists. |
| 🟨 | yellow | **The author's rulings, readings and inputs**, taken as given. These are what the chain stands on. |
| 🟥 | red | **Not yet done**: not typed in Lean for an arbitrary fragment, or not derived. |

The same colours mean the same thing on every page.

**Read it this way.** The second band is Paper 5's chain for an arbitrary fragment of the world. K1, K2 and K3 are proved, K3 for one site's algebra. K4, K5 and the route to the far end are not typed for an arbitrary fragment. On the author's rulings, the Calls board carries twenty ends of record. The main ones are K1 to K5 and Paper 5's six closing items, proved together on one example drawn in Spencer-Brown's modulators, with a share of whole bills in place of an outcome probability. Beside them stand the far end on the occupant's fragment on n rings, and older ends on tallies. The older K4 end on two Gaussian numbers per heading was retired on 23 December, and the older K5 end is restated on two held rings. The third band is the tube-form world, an older model. There every stage is met, and the assembly theorem reaches the far end with no open condition; those are complete proofs about that one model. That this model is the world of record (W-04) stands on the author's records 134 to 138. Each part of the chain has a page, in the same format: a diagram, then theorem cards with every symbol defined. The pages are [K1 and K2](Boards/K1K2), [the K3 chain](Boards/K3Chain), [K4](Boards/K4), [the map to the far end](Boards/Map) and [the calls](Boards/Calls).

## Layout

| Folder | What | Lean files |
|---|---|---|
| `Chain/Definitions`, `Chain/Theorems` | The tree: every definition and theorem file of the chain, once. Two superseded copies, kept for history in `Chain/Theorems/Old`, are not in this number | 6,599 |
| `Boards/` | One folder for each of the five whiteboards the work is mapped on. Each has an entry file, its file list with sha256, an axiom audit and a README | 5 boards |
| `Checks/` | Check files and libraries: the Seeker's ports and check libraries, the *Laws of Form* series, and frame, knock, tube and way-round checks. They are checks of the chain, not part of it | 597 |

### The boards

| Board | Whiteboard | Entries | Modules in its chain |
|---|---|---|---|
| [`Boards/Map`](Boards/Map) | The full quantum chain: K1 to the far end (the map) | 26 | 636 |
| [`Boards/K1K2`](Boards/K1K2) | K1 and K2: the score and the readout algebra | 107 | 485 |
| [`Boards/K3Chain`](Boards/K3Chain) | The K3 chain: from the sentence to the complex unit | 67 | 707 |
| [`Boards/K4`](Boards/K4) | K4: two systems together (clauses 25 to 28) | 24 | 377 |
| [`Boards/Calls`](Boards/Calls) | The calls: the inputs behind the chain's ends of record (BASIS 79) | 55 | 1411 |

Lean builds one copy of each module, so the boards share the one tree in `Chain/`. A board's "tree" is its entry file and everything that file imports. `FILES.txt` in each board lists that tree.

## Building

The toolchain is Lean `v4.33.1` (`lean-toolchain`). Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`.

```
lake exe cache get              # Mathlib's prebuilt files
lake build Boards.Calls.Board   # one board's chain
lake build                      # the whole tree and the five boards
lake build Seeker049Check       # any check library, by name (see lakefile.toml)
```

To audit any set of modules, import `Boards.Audit.AuditModules` and run `#auditModules <prefix> …`. Each board's `Audit.lean` does this for its chain.

## Hygiene

- No `sorry` and no `native_decide` in the tree. Two theorem files raise the heartbeat limit for one declaration each (`set_option maxHeartbeats … in`); nothing raises it globally.
- The chain's definitions are in `Definitions/`. Some theorem files also define the small worlds, models and counterexamples their own theorems use.
- Header fields record `inputs_revision` and `mathlib_rev`.

## Not included

These are left out: the authors' scratch files, folders marked deprecated, one-off audit stubs, and build output.

## For AI readers and agents

- [`llms.txt`](llms.txt): a plain-text map of the repository, with what it claims and what it does not, for language models (also at the website's root).
- [`AGENTS.md`](AGENTS.md): how a coding agent builds, audits and works in the tree.
- [`index.json`](index.json): every module under the five boards, with its path, sha256, boards, header title and status, and each theorem with the axioms it depends on. Regenerate with `tools/` (see `AGENTS.md`).
- [`CITATION.cff`](CITATION.cff): citation metadata.

## Citing

Cite the concept DOI, [10.5281/zenodo.25022021](https://doi.org/10.5281/zenodo.25022021), which always resolves to the latest release. Release v1.0 (BASIS 35, 9 December 2026) is [10.5281/zenodo.25022022](https://doi.org/10.5281/zenodo.25022022). Release V1.1 (BASIS 38, 9 December 2026) is [10.5281/zenodo.25027938](https://doi.org/10.5281/zenodo.25027938). Release V1.2 (BASIS 44, 10 December 2026) is [10.5281/zenodo.25077561](https://doi.org/10.5281/zenodo.25077561). Release V1.3 (BASIS 54, 11 December 2026) is [10.5281/zenodo.25113821](https://doi.org/10.5281/zenodo.25113821). Release V1.4 (BASIS 58, 13 December 2026) is [10.5281/zenodo.25178601](https://doi.org/10.5281/zenodo.25178601). Release V1.5 (BASIS 64, 16 December 2026) is [10.5281/zenodo.25330324](https://doi.org/10.5281/zenodo.25330324). V1.6 (BASIS 64, the tree to row 3676, 20 December 2026) is [10.5281/zenodo.25464915](https://doi.org/10.5281/zenodo.25464915). V1.7 (BASIS 71, the tree to row 4420, 22 December 2026) is [10.5281/zenodo.25551543](https://doi.org/10.5281/zenodo.25551543). V1.8 (BASIS 79, the tree to row 5617, 24 December 2026) is [10.5281/zenodo.25605293](https://doi.org/10.5281/zenodo.25605293).
