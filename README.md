# The Quantum Chain

The Lean 4 formalization of the quantum chain of the Admissibility Physics Framework (APF). It goes from the score (Paper 5, K1) through the readout algebra (K2), the quarter turn (K3) and two systems together (K4 and K5) to the far end: effects, states and the trace rule.

Author: Ethan Brooke ([ORCID 0009-0001-2261-4682](https://orcid.org/0009-0001-2261-4682)). The files were written in the author's Prove2Me work, fall 2026, by the seats named in each file's header (the builder, Sib and the Seeker), on the author's rulings.

## Status, read before anything else

- **Every theorem is proved as stated, with no sorry,** on Lean's standard axioms (propext, Classical.choice, Quot.sound) or fewer. Each board's audit (below) shows this for every theorem in its chain.
- **The chain is proved in a supplied world,** on the author's rulings, readings and inputs. At the builder's BASIS version 31 (8 December 2026), 33 of them stand behind the chain's seven ends.
- **Nothing here is derived from the six inputs** (FOUNDATION_INPUTS, revision 2026-11-28.1).
- **What this repository does not claim:** that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. Nor that K1 to K5, or any of their clauses, is discharged.

Each file's header carries its own `status`, `source` and `statement`. They say what was proved, on what, and what was not.

## The chain

Paper 5 sets out what a quantum theory has to supply, in five stages and a target. Each stage is a set of clauses, K1 to K5, and the target is the "far end": effects, states and the trace rule. The diagram shows how each stage stands in this repository. An arrow means "rests on". A dashed arrow is a reading, or holds only in the one world.

```mermaid
flowchart TD
    IN["<b>The six inputs</b><br/>FOUNDATION_INPUTS 2026-11-28.1<br/>with the Laws of Form basement"]
    K1["<b>K1 · the score</b><br/>a bilinear form on pairs of outcomes<br/><i>clauses 1–3</i>"]
    K2["<b>K2 · the readout algebra</b><br/>words modulo a congruence:<br/>the algebra of observables<br/><i>clauses 4–12</i>"]
    K3["<b>K3 · the quarter turn</b><br/>a central J with J² = −1:<br/>the algebra is complex<br/><i>clauses 13–24</i>"]
    K4["<b>K4 · two systems together</b><br/>the tensor product, both factors<br/>sharing one i<br/><i>clauses 25–28</i>"]
    K5["<b>K5 · the Choi corner</b><br/>complete positivity, through<br/>the Choi–Jamiołkowski map<br/><i>clauses 29–32</i>"]
    FE["<b>The far end</b><br/>effects, states and the trace rule<br/>p = tr(ρE), as a target"]

    W["<b>The one world of record</b><br/>a cubic lattice with ℤ₄ gauge links:<br/>the tube form, a quarter flux quantum<br/>through one plaquette in each 2×2 cell"]
    K3C["<b>The K3 chain</b><br/>from the re-entering mark<br/>to the complex unit"]
    ASM["<b>The assembly theorem</b><br/>from the mark to the far end,<br/>at every situation, no open condition"]
    CALLS["<b>33 rulings, readings and inputs</b><br/>behind the chain's seven ends<br/>(BASIS 31)"]

    IN -. "not derived" .-> K1
    K1 --> K2 --> K3 --> K4 --> K5 --> FE
    K3C -. "at one place" .-> K3
    W --> ASM
    K3C --> ASM
    ASM -. "in the one world only" .-> FE
    CALLS --> W
    CALLS --> K3C

    classDef typed fill:#e3f4e1,stroke:#3c8a3a,color:#123;
    classDef target fill:#f4f4f4,stroke:#777,color:#222;
    classDef supplied fill:#fff6d6,stroke:#b38f00,color:#332;
    classDef inputs fill:#efe6fb,stroke:#6b4fa0,color:#213;
    class K1,K2,K3C,ASM typed;
    class K3,K4,K5,FE target;
    class W,CALLS supplied;
    class IN inputs;
```

| Colour | Meaning |
|---|---|
| green | typed and proved in Lean |
| grey | Paper 5's stage, typed as stated, for any fragment, with named hypotheses |
| yellow | supplied, or resting on the author's rulings |
| purple | in the inputs file; nothing in the chain is derived from it yet |

**Read it this way.** In the one world, a supplied lattice world, every stage is met and the assembly theorem reaches the far end with no open condition. For an arbitrary fragment of the world, K1 and K2 are typed with named hypotheses. K3 is reached at one place through the K3 chain. The routes through K4 and K5 to the far end are not typed. Each stage has a page under `Boards/`; [K4](Boards/K4) is the first written in full.

## Layout

| Folder | What | Lean files |
|---|---|---|
| `Chain/Definitions`, `Chain/Theorems` | The tree: every definition and theorem file of the chain, once | 1,493 |
| `Boards/` | One folder for each of the five whiteboards the work is mapped on. Each has an entry file, its file list with sha256, an axiom audit and a README | 5 boards |
| `Checks/` | Check files and libraries: the Seeker's ports and check libraries, the *Laws of Form* series, and frame, knock, tube and way-round checks. They are checks of the chain, not part of it | 597 |

### The boards

| Board | Whiteboard | Entries | Modules in its chain |
|---|---|---|---|
| [`Boards/Map`](Boards/Map) | The full quantum chain: K1 to the far end (the map) | 26 | 636 |
| [`Boards/K1K2`](Boards/K1K2) | K1 and K2: the score and the readout algebra | 107 | 485 |
| [`Boards/K3Chain`](Boards/K3Chain) | The K3 chain: from the sentence to the complex unit | 67 | 707 |
| [`Boards/K4`](Boards/K4) | K4: two systems together (clauses 25 to 28) | 24 | 377 |
| [`Boards/Calls`](Boards/Calls) | The calls: the rulings behind the chain's seven ends | 6 | 190 |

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

- No `sorry`, no `native_decide`, and no raised heartbeat limit in the tree.
- Theorem files hold theorems only; definitions are in `Definitions/`.
- Header fields record `inputs_revision` and `mathlib_rev`.

## Not included

These are left out: the authors' scratch files, folders marked deprecated, one-off audit stubs, and build output.
