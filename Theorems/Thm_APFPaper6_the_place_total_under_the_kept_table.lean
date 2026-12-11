/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_place_total_under_the_kept_table
title: With three directions the kept table reverses and triples the total of the six numbers at a place, whatever the pattern, and the table as first filed multiplies it by five; a pattern that totals nothing still totals nothing after either table
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 21a86da35ba95f593d6548ff9193745b44db35f419ae4edbbb233ad7b7d8b941), kept in Old/ as
 Thm_APFPaper6_the_place_total_under_the_kept_table_pre-restating_v189_2026-11-21.lean. No declaration is
 changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 6 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWavesKept3 (pass 68); Def_APFPaper6_LongWaves3 (pass 65, the total of a pattern);
 Def_APFPaper6_TurnRule3 (pass 61). The author's "Let’s keep pushing here" of 2026-11-19 12:18 HST.
consumes_inputs: none.
statement: (the_kept_table3_reverses_and_triples_the_place_total) for any pattern of six numbers, the
 total of the kept table on it is minus three times its total.
 (the_first_table3_multiplies_the_place_total_by_five) the total of the table of pass 61 on it is five
 times its total. (what_totals_nothing_still_totals_nothing_after_the_table) a pattern whose six numbers
 total nothing has a total of nothing after the kept table.
reading: at a place the table does to the total what it does to a long wave, for every pattern. So the
 total of the numbers at a place cannot tell, at that record, whether the pattern has anything in it but
 a long wave.
not_claimed: anything about the total after the hop that follows the table, where patterns at
 neighbouring places come together; that the patterns that total nothing are exactly the ones the kept
 table triples (by machine, kept to the planes; not typed).
-/
import Definitions.Def_APFPaper6_LongWavesKept3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_kept_table3_reverses_and_triples_the_place_total (x : Headings6) :
    h6sum (tableStep3K x) = nscale (-3) (h6sum x) := by
  simp only [h6sum, tableStep3K, plus5, qmul, nadd, nscale]
  congr 1 <;> ring

theorem the_first_table3_multiplies_the_place_total_by_five (x : Headings6) :
    h6sum (tableStep3 x) = nscale 5 (h6sum x) := by
  simp only [h6sum, tableStep3, plus5, qmul, nadd, nscale]
  congr 1 <;> ring

theorem what_totals_nothing_still_totals_nothing_after_the_table (x : Headings6)
    (hx : h6sum x = ⟨0, 0, 0, 0⟩) : h6sum (tableStep3K x) = ⟨0, 0, 0, 0⟩ := by
  rw [the_kept_table3_reverses_and_triples_the_place_total, hx]
  simp [nscale]

end APFPaper6.TurnRule3
