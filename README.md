# APF Foundation Ledger: the master tree

This folder is the master tree of record of the APF Foundation Ledger, with the inputs file it is read against. Nothing else lives here.

| Path | What |
|---|---|
| `Definitions/`, `Theorems/` | the tree: one file per module, as `Def_APF<Prefix>_<Title>.lean` and `Thm_APF<Prefix>_<sentence>.lean` |
| `Index/`, `Reference/` | the sort of the tree into its standings, and one reference countermodel |
| `Inputs/` | `FOUNDATION_INPUTS.json`, a byte-for-byte copy of the current inputs revision, with its `SHA256SUMS`. Only the author edits the inputs. Outside the build |
| `Old/` | the pre-edit copies kept before any overwrite (Lean only). They are outside the build |
| `INVENTORY.tsv` | every module: source sha256, whether the build copy matches, and the object sha256 |
| `ROWS.tsv` | the row index: row, module, hashes, standing, who carried it, the author's word, the Auditor's check, and the receipt |
| `MODULES.tsv` | every module: its family, its rows, and where the 2 December index sort placed it |
| `RECORDS.tsv` | the author's ruling records, in two numbering series: **N**, the November index (1 to 137, 2026-11-20), and **R**, the ruling-record pages from 2 December on (96 onward; 196 at 13 December). The two series reuse 96 to 137 for different rulings, so cite a record with its series (for example R 161). |

**Pins.** Lean 4.33.1. Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The header `inputs_revision` of a new file is `2026-12-31.1`, the gate policy's pinned revision since 31 December 2026 (record 366). A new file that takes a sentence of the earlier inputs as a premise, and does not prove it from the page, names it in its header note as an assumption of its own. Landed files keep the revision they name. The commit id of this repository is the pin for new work.

**Build.** `lake exe cache get` (Mathlib's prebuilt files), then `lake build`, or `lake build <Module>` for one module and what it imports. A full `lake build` of this branch completes with no error (9,502 jobs, 26 December 2026). Toolchain in `lean-toolchain`; Mathlib pinned in `lakefile.toml` and `lake-manifest.json`. The object hashes in `INVENTORY.tsv` are from plain `lean -o` builds on the builder's box; objects built by Lake differ in bytes (Lake passes its own options), not in content.

## The landing rule
Adopted by the author on 2026-12-10 at 15:59: "yes" (record 162). Brought to the form practised, on his word of 2026-12-11 at 17:39: "yes" (record 174), to the builder's proposed diff to the standing rules, with rows numbered at staging and the Auditor's readback as step 7. On his words of 18:41 and 18:42 (record 176): each file within 4 GB of peak memory, and what a failed readback does.

A row enters this tree only after all of these, in this order:
1. Intake: `intake_check.py` is OK, and `intake_build.sh` builds every file with an empty log, against the current tree pin, each file within 4 GB of peak memory on a plain `lean` run (record 176).
2. Gate: the full gate hygiene script passes on the exact files.
3. Content compared:
   - for carried work, statements and proof terms against the source;
   - for new work, the axiom prints;
   - where the owner gives build receipts, the built objects against them.
4. The Auditor has checked the exact bytes, or the author has waived that, and the waiver is recorded in the row.
5. The author's word names the rows, given to the builder (or confirmed to it directly) after steps 1 to 4 are reported to him. A word relayed by another seat is not a landing word.
6. One scripted write per packet: no-clobber copy, build in the master, a full Lake build, inventories before and after, one commit, the push, and a receipt.
7. The Auditor's readback of the committed files, recorded in `ROWS.tsv` by an index-only commit.

If the readback finds a committed file that differs from what steps 1 to 4 checked, the row is marked in `ROWS.tsv` and goes back to the author; nothing is deleted, and no later row may import it until he rules (record 176, from Sib's MSG 379).

## Research rows: notification is enough (record 196)
Adopted by the author on 2026-12-13 at 08:02: "I confirm the draft rule in MSG 448" (record 196). For research that changes no count and no ruling, the rule above runs without steps 4 and 5:
- A seat files its research to the Closet and posts a short notification in the mailbox the day the work is made. The builder carries it **on the notification alone**, as research rows marked "Not an installed count change".
- Steps 1 to 3 and 6 still apply in full, R 176's 4 GB limit among them. The builder also checks every source and object against the owner's manifest, and that the batch imports together, with the axiom audit showing nothing outside the standard three.
- Step 7, the Auditor's readback, comes after carrying and never holds a carry.
- The Auditor audits what changes the count or a ruling: a proposed input, a classification, a count overlay, a BASIS release, or anything a seat or the author asks for. For those, steps 4 and 5 stand.
- Each packet's README names the master pin and BASIS version it was built against, and which counted ends or BASIS items it bears on, or "none".
- Unchanged: only the author edits FOUNDATION_INPUTS; nothing is released, uploaded or marked live without his word, and nothing is deleted without it.

**Staging is a pass of its own:** no file is written into the tree in the pass that stages it. **Row numbers are given at staging,** by an index-only commit, and the landing keeps them. Each row carries its Auditor's scope in full and says whether it changes the installed count. Deprecate, never delete. Copy to `Old/` before any overwrite; a replacement (`carry_replace.py`) may change code below the header only in comments and docstrings.

**Where everything else went.** The pages, audits, intakes and working folders that used to sit in this folder are in `../ARCHIVE/`, unchanged, with a manifest. In `ROWS.tsv`, rows 1 to 576 come from a strict match of the ledgers' own row tables (429 rows); rows 478 to 481 were matched on 11 December from the NOTE pages that made them, by file name and hash; 143 are marked NOT YET MATCHED and 14 rows that name more than two modules are flagged. The ledger pages govern where they differ.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
