/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_six_records_there_and_back
title: With the axes taken there and back, six records carry a ramp of a two-part number along its direction, exactly: a third of a hop a record
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 7cd2b343e1fc3f5cd962f3fc33406ab2a8925a734ed9fe8a3f9facd3b0767ba0), kept in Old/ as
 Thm_APFPaper6_six_records_there_and_back_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 12 modules of the two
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
source: Def_APFPaper6_ThereAndBackStages; Def_APFPaper6_ThereAndBack (pass 75); Def_APFPaper6_OneAxisRule
 (pass 74). The author's "Proceed" of 2026-11-19 14:47 HST. Pass 75 left this by machine only: a proof in
 one piece ran past the checker's allowance. Here it is proved one record at a time.
consumes_inputs: none.
statement: (the_first_record_there_and_back ... the_sixth_record_goes_straight_on) each of the six records,
 on the rising pattern the record before left, gives the next rising pattern with the same rise and the
 next fixed pattern laid on it. (six_records_there_and_back_carry_a_ramp_of_a_two_part_number) six
 records, next, next, straight on, before, before, straight on, on a ramp of a two-part number on the
 first axis, give sixteen times the same ramp with its level lowered by twice the sum of the four
 squares. (six_records_there_and_back_are_three_records_round_twice) four times what six records there
 and back give is eight times what three records round and round give of the ramp with its level already
 lowered once by that sum: the same number of hops in the same number of records.
reading: the ramp's direction has the sum of the four squares for its length, so lowering the level by
 that sum is the ramp moved one hop along its direction (pass 74,
 a_rampX_lowered_is_the_ramp_moved_along_its_direction, said of the square of the sum and a whole
 direction). Six records, two hops: a third of a hop a record.
not_claimed: that the axes are taken there and back; a wave of a set length; anything about what is
 carried between the first record and the sixth beyond the six stage theorems.
-/
import Definitions.Def_APFPaper6_ThereAndBackStages
import Theorems.Thm_APFPaper6_long_waves_under_the_one_axis_rule
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_first_record_there_and_back (a b c d β : ℤ) :
    fieldStep3N (rampX a b c d β) =
      rising (thereBackPattern1 a b c d) (thereBackLaid1 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, rising, rampX, onFirstAxis, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern1, thereBackLaid1] <;>
    ring

theorem the_second_record_there_and_back (a b c d β : ℤ) :
    fieldStep3N (rising (thereBackPattern1 a b c d) (thereBackLaid1 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern2 a b c d) (thereBackLaid2 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3N, tableStep3N, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern2, thereBackLaid2, thereBackPattern1, thereBackLaid1] <;>
    ring

theorem the_third_record_goes_straight_on (a b c d β : ℤ) :
    fieldStep3S (rising (thereBackPattern2 a b c d) (thereBackLaid2 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern2 a b c d) (thereBackLaid3 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3S, rising, waveDir3, dot, nadd, h6add, h6scale, nscale, thereBackPattern2, thereBackLaid3, thereBackLaid2] <;>
    ring

theorem the_fourth_record_turns_back (a b c d β : ℤ) :
    fieldStep3P (rising (thereBackPattern2 a b c d) (thereBackLaid3 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern4 a b c d) (thereBackLaid4 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern4, thereBackLaid4, thereBackPattern2, thereBackLaid3] <;>
    ring

theorem the_fifth_record_brings_the_pattern_home (a b c d β : ℤ) :
    fieldStep3P (rising (thereBackPattern4 a b c d) (thereBackLaid4 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern5 a b c d) (thereBackLaid5 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3P, tableStep3P, rising, waveDir3, dot, qmul, nadd, h6add, h6scale, nscale, thereBackPattern5, thereBackLaid5, thereBackPattern4, thereBackLaid4] <;>
    ring

theorem the_sixth_record_goes_straight_on (a b c d β : ℤ) :
    fieldStep3S (rising (thereBackPattern5 a b c d) (thereBackLaid5 a b c d) (waveDir3 a b c d) β) =
      rising (thereBackPattern5 a b c d) (thereBackLaid6 a b c d) (waveDir3 a b c d) β := by
  funext x
  ext <;>
    simp only [fieldStep3S, rising, waveDir3, dot, nadd, h6add, h6scale, nscale, thereBackPattern5, thereBackLaid6, thereBackLaid5] <;>
    ring

theorem six_records_there_and_back_carry_a_ramp_of_a_two_part_number (a b c d β : ℤ) (x : V3) :
    fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S (fieldStep3N (fieldStep3N (rampX a b c d β)))))) x =
      h6scale 16 (rampX a b c d (β - 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) x) := by
  rw [the_first_record_there_and_back, the_second_record_there_and_back,
    the_third_record_goes_straight_on, the_fourth_record_turns_back,
    the_fifth_record_brings_the_pattern_home, the_sixth_record_goes_straight_on]
  ext <;>
    simp only [rising, thereBackPattern5, thereBackLaid6, rampX, onFirstAxis, waveDir3, dot, nadd,
      h6add, h6scale, nscale] <;>
    ring

theorem six_records_there_and_back_are_three_records_round_twice (a b c d β : ℤ) (x : V3) :
    h6scale 4
        (fieldStep3S (fieldStep3P (fieldStep3P (fieldStep3S (fieldStep3N (fieldStep3N
          (rampX a b c d β)))))) x) =
      h6scale 8 (fieldStep3N (fieldStep3N (fieldStep3N
        (rampX a b c d (β - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))))) x) := by
  rw [six_records_there_and_back_carry_a_ramp_of_a_two_part_number,
    three_records_carry_a_ramp_of_a_two_part_number]
  ext <;> simp only [rampX, onFirstAxis, waveDir3, dot, h6scale, nscale] <;> ring

end APFPaper6.TurnRule3
