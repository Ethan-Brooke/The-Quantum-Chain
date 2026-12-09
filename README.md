# The Quantum Chain

The Lean 4 formalization of the quantum chain of the Admissibility Physics Framework (APF). It goes from the score (Paper 5, K1) through the readout algebra (K2), the quarter turn (K3) and two systems together (K4 and K5) to the far end: effects, states and the trace rule.

Author: Ethan Brooke ([ORCID 0009-0001-2261-4682](https://orcid.org/0009-0001-2261-4682)). The files were written in the author's Prove2Me work, fall 2026, by the seats named in each file's header (the builder, Sib and the Seeker), on the author's rulings.

## Status, read before anything else

- **Every theorem is proved as stated, with no sorry,** on Lean's standard axioms (propext, Classical.choice, Quot.sound) or fewer. Each board's audit (below) shows this for every theorem in its chain.
- **The chain is proved in a supplied world,** on the author's rulings, readings and inputs. At the builder's BASIS version 30 (8 December 2026), 36 of them stand behind the chain's seven ends.
- **Nothing here is derived from the six inputs** (FOUNDATION_INPUTS, revision 2026-11-28.1).
- **What this repository does not claim:** that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. Nor that K1 to K5, or any of their clauses, is discharged.

Each file's header carries its own `status`, `source` and `statement`. They say what was proved, on what, and what was not.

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
