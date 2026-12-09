/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_square_is_round_in_the_family
title: What is round is the square, and its turns belong to the family of finer grids: every pair of whole numbers gives a turn that keeps the squared distance; the three-four-five turn takes five along a row to three-and-four, carries a grid into the grid five times finer and not into itself, and taken any number of times never brings the row back
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 0ae3e139b3f3a5f3a780d56d857cb24b82ffb2287142e58f9235965653824e6d), kept in Old/ as
 Thm_APFPaper6_the_square_is_round_in_the_family_pre-restating_v189_2026-11-21.lean. No declaration is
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 1 module of the two seats
 and the repository. None of them is a declared-input module (a module named Def_APF_B.._DeclaredInput..), so
 its code uses no declared form of an input and none of B03 or B05.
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
source: Def_APFPaper6_RoundCone. Thm_APFPaper6_boosts_live_in_the_family (pass 55: the stretches are
 symmetries of the family and of no one grid). Thm_APFPaper6_hop_cone_on_a_grid_is_not_round (pass 56: no
 hop-keeping map of one grid takes the row to the slant). Paper 5 Supplement v7.33:3551-3564, read for
 pass 43 ("exact circle closure needs infinite order"; a finite calibration certifies only a
 finite-resolution cover). Codebank `apf/irrational_gate_holonomy.py`, read 2026-11-14; the other seat's
 note of 2026-11-19 reports its gate as two exchanges at the 3-4-5 angle (not re-read today). The author's
 ruling of 2026-11-18 15:17 HST: a context has finitely many held states and a continuum only through a
 family of finer resolutions.
consumes_inputs: none. SUPPLIED: whole and rational points.
statement: (pairTurn_keeps_the_square) the turn of a pair of whole numbers, not both nothing, keeps the
 squared distance of every rational point. (the_345_turn_takes_the_row_to_the_slant) the turn for 2 and 1
 takes (5, 0) to (3, 4). (the_345_turn_leaves_the_grid) it takes (1, 0) to (3/5, 4/5), which is no whole
 point. (and_lands_in_the_grid_five_times_finer) it takes every whole point to a whole point over five.
 (turn345_multiplies_the_square_by_25) with the five left in, squared distance is multiplied by 25.
 (turn345_mod_five) taken once or more from (1, 0), the two numbers leave 3 and 4 on division by five.
 (the_345_turn_never_brings_the_row_back) so the second number is never nothing.
 (each_use_needs_a_grid_five_times_finer) and neither number is ever a multiple of five.
reading: one grid has four turns (pass 56). The family of finer grids has a turn for every pair of whole
 numbers, and one of them never returns, so its uses never repeat. Each use needs a grid five times finer.
 This is the same shape as the boosts of pass 55, and the same gate the codebank uses on the carrier,
 here applied to the grid of contexts.
not_claimed: that the uses of the turn come as close as one likes to every direction (standard; not
 typed); that contexts stand on rational points; that the family of contexts the author ruled on contains
 turned grids.
-/
import Definitions.Def_APFPaper6_RoundCone
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.RoundCone

/-- Every pair of whole numbers gives a turn that keeps the squared distance. -/
theorem pairTurn_keeps_the_square (p q : ℤ) (hpq : (p : ℚ) ^ 2 + (q : ℚ) ^ 2 ≠ 0) (v : ℚ × ℚ) :
    sqLenQ (pairTurn p q v) = sqLenQ v := by
  unfold sqLenQ pairTurn
  dsimp only
  field_simp
  ring

theorem the_345_turn_takes_the_row_to_the_slant :
    pairTurn 2 1 ((5 : ℚ), (0 : ℚ)) = ((3 : ℚ), (4 : ℚ)) := by
  unfold pairTurn
  apply Prod.ext <;> norm_num

theorem and_lands_in_the_grid_five_times_finer (z : ℤ × ℤ) :
    pairTurn 2 1 ((z.1 : ℚ), (z.2 : ℚ)) =
      (((turn345 z).1 : ℚ) / 5, ((turn345 z).2 : ℚ) / 5) := by
  unfold pairTurn turn345
  apply Prod.ext
  · dsimp only
    push_cast
    ring
  · dsimp only
    push_cast
    ring

theorem the_345_turn_leaves_the_grid :
    pairTurn 2 1 ((1 : ℚ), (0 : ℚ)) = ((3 : ℚ) / 5, (4 : ℚ) / 5) ∧
      ¬ ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) = pairTurn 2 1 ((1 : ℚ), (0 : ℚ)) := by
  have h : pairTurn 2 1 ((1 : ℚ), (0 : ℚ)) = ((3 : ℚ) / 5, (4 : ℚ) / 5) := by
    unfold pairTurn
    apply Prod.ext <;> norm_num
  refine ⟨h, ?_⟩
  rintro ⟨z, hz⟩
  rw [h] at hz
  have h1 : (z.1 : ℚ) = 3 / 5 := (Prod.ext_iff.mp hz).1
  have h2 : (5 : ℚ) * (z.1 : ℚ) = 3 := by
    rw [h1]
    norm_num
  have h3 : (5 : ℤ) * z.1 = 3 := by exact_mod_cast h2
  omega

theorem turn345_multiplies_the_square_by_25 (v : ℤ × ℤ) : sqLen (turn345 v) = 25 * sqLen v := by
  unfold sqLen turn345
  dsimp only
  ring

theorem turn345_mod_five (n : ℕ) :
    (turn345^[n + 1] ((1 : ℤ), (0 : ℤ))).1 % 5 = 3 ∧
      (turn345^[n + 1] ((1 : ℤ), (0 : ℤ))).2 % 5 = 4 := by
  induction n with
  | zero =>
    simp [turn345]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    generalize turn345^[k + 1] ((1 : ℤ), (0 : ℤ)) = w at h1 h2 ⊢
    unfold turn345
    dsimp only
    constructor <;> omega

/-- Taken any number of times, the three-four-five turn never brings the row back. -/
theorem the_345_turn_never_brings_the_row_back (n : ℕ) :
    (turn345^[n + 1] ((1 : ℤ), (0 : ℤ))).2 ≠ 0 := by
  have h := (turn345_mod_five n).2
  omega

theorem each_use_needs_a_grid_five_times_finer (n : ℕ) :
    (turn345^[n + 1] ((1 : ℤ), (0 : ℤ))).1 % 5 ≠ 0 ∧
      (turn345^[n + 1] ((1 : ℤ), (0 : ℤ))).2 % 5 ≠ 0 := by
  have h := turn345_mod_five n
  omega

end APFPaper6.RoundCone
