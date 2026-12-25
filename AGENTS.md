# AGENTS.md

Instructions for AI coding agents working in this repository. Humans: see [README.md](README.md).

## What this repository is

The Lean 4 tree of the quantum chain of the Admissibility Physics Framework (APF), author Ethan Brooke. It is a published snapshot: each GitHub release is archived on Zenodo (concept DOI 10.5281/zenodo.25022021). The Lean files are written and reviewed elsewhere, in the author's working tree (the master tree), and carried here byte for byte.

## Rules

1. **Do not edit files in `Chain/`.** Every file there is a copy of a file in the master tree, and each board's `FILES.txt` records its sha256. If a proof or statement needs changing, say so; do not change it here. New files arrive only as copies from the master tree, with the boards' `FILES.txt`, `Audit.out` and `index.json` regenerated.
2. **Never add `sorry`, `native_decide` or new axioms.** Every theorem rests on at most propext, Classical.choice and Quot.sound. Two files raise `maxHeartbeats` for one declaration each; do not add more, and never raise it globally.
3. **The chain's definitions live in `Chain/Definitions/`.** Some theorem files also define the small worlds, models and counterexamples their own theorems use; those definitions are local to that file's results.
4. **Keep the claims as they are stated.** Anything you write about this repository (READMEs, the site, release notes, summaries) must keep its limits:
   - the chain is proved in a supplied world, on the author's rulings, readings and inputs;
   - give the scope with the count every time: for one drawn example, the twenty results stand on the calculus of the Laws of Form alone, with 31 readings disclosed; this says what the drawing proves, and nothing of the world;
   - what B06 and record 193 ask is proved of that drawing, and neither is derived of the world; for any wider claim they are premises again, and so is call 8;
   - say that the example's choices are choices: a completed action is assigned no record, a record holds back every line that would move its ring, each place drawn costs one unit, and an attempt that fails or is held back costs nothing;
   - say what the ends stand on, by name. Do not speak of the inputs as a set with a number (the author, 24 December 2026);
   - no claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived;
   - K1 to K5 are discharged, by the author's ruling, only in the scopes of records 253, 255, 256, 257 and 258, on one fragment of held rings; no claim is made of them for an arbitrary fragment;
   - since BASIS 79 those ends are said of one example, and since BASIS 81 of one drawn with its movers and its records too (records 278, 283 and 284); no claim that every context or link has that form;
   - the closing theorem's item (iv) is about shares of whole bills; no claim that a share is a chance.

   A theorem's scope is what its header's `statement` says, on the hypotheses named there. Do not generalize it.

## File headers

Files in `Chain/` open with a block comment holding these fields. Theorem files from the later rows carry all of them; some early files and most definition files carry only some:

| Field | Meaning |
|---|---|
| `name` | the node's name; the file name is `Thm_<name>.lean` or `Def_<name>.lean` |
| `title` | the result in words |
| `inputs_revision` | the FOUNDATION_INPUTS revision the file was written against |
| `mathlib_rev` | the pinned Mathlib commit |
| `source` | whose ruling or request it rests on, and what it was carried from |
| `status` | what was proved: `PROVED`, `PROVED, on the named hypotheses`, and so on |
| `statement` | the theorems, in words, numbered |
| `note` | what it changes and what it does not claim |

Read `status` and `statement`, where present, before citing any theorem.

## Layout

| Path | What |
|---|---|
| `Chain/Definitions`, `Chain/Theorems` | the tree, one copy of each module |
| `Boards/<Board>/Board.lean` | a board's entry modules; its chain is everything that file imports |
| `Boards/<Board>/FILES.txt` | that chain, with sha256 (`[entry]` marks entry modules) |
| `Boards/<Board>/Audit.lean`, `Audit.out` | the axiom audit of the chain, and its output |
| `Boards/Calls` | the rulings, readings and inputs behind the chain's ends of record, with the count's history |
| `Checks/` | check libraries; they check the chain and are not part of it |
| `NOTATION.md` | one symbol, one meaning, with the Lean name for each |
| `index.json` | every module under the boards, its theorems and their axioms |
| `site/`, `docs/` | the website's builder and its output (GitHub Pages serves `docs/`) |
| `tools/` | the generator of `index.json` |

## Commands

```
lake exe cache get                     # Mathlib's prebuilt files
lake build Boards.Calls.Board          # one board's chain
lake build                             # the whole tree and the five boards
lake env lean Boards/Calls/Audit.lean  # a board's axiom audit; compare with Audit.out
lake build Seeker049Check              # any check library, by name (see lakefile.toml)
```

Toolchain: Lean v4.33.1 (`lean-toolchain`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

To regenerate `index.json` after the tree changes:

```
lake build Boards                      # the five boards
lake env lean tools/Index.lean         # writes index.tsv: every declaration with its axioms
python3 tools/mkindex.py               # writes index.json
```

To rebuild the website after a board README changes: `(cd site && npm install)` once, then `python3 site/build.py`.

## Finding things

- Start from `index.json`: search `title` and `status`, then the theorem names. File names are long sentences; the header's `title` is the short form.
- A board's README gives its diagram and a card for each entry theorem, with every symbol defined.
- `Boards/Calls/README.md` lists what the ends stand on, at the current BASIS version, and the companions with their limits.
