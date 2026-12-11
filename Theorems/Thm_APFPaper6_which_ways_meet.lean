/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_which_ways_meet
title: For the choice of which ways meet: ways that end with one heading hold numbers on one line, and ways that end with different headings hold numbers on different lines and can go on to different places; and the weight under the other choice
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 76ada50f71270c61396d3c5cc6a5b8402a76287aa3ae2a2101dc51f0dc5ab308), kept in Old/ as
 Thm_APFPaper6_which_ways_meet_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: Def_APFPaper6_NumbersAtAHeading; Def_APFPaper6_PairsOfWays and Def_APFPaper6_PairsOfWays3 (pass
 63); Def_APFPaper6_TurnRule3Headings (pass 62). The author's "tee up the choice" of 2026-11-19 09:12 HST.
 TEE_UP_which_ways_meet_2026-11-19 sets the two answers out.
consumes_inputs: none.
statement: (heading_total_of_a_place_reading) the total read at the end's place and heading, for a
 reading of the place alone, is the total of pass 63. (the_number_at_a_heading_lies_on_one_line) with two
 directions, the total of the numbers of the ways that end with heading e, from any place and any starting
 heading s, lies on the line that is as many eighth turns from the first line as there are quarter turns
 from s to e. (a_number_on_two_lines_is_nothing) the four lines have only nothing in common.
 (the_pair_number_lies_on_the_line_of_the_turn_between) the mirror of a number on line j times a number on
 line k lies on the line of k less j. (two_numbers_on_one_line_have_a_plain_pair_number) so for two
 numbers on one line it has no second part: a whole number with a sign.
 (headings_are_told_apart_by_what_comes_next) with two directions, for two different headings at the
 start there is a place that a way with the first reaches at the next record and no way with the second
 does. (headings3_are_told_apart_by_what_comes_next) the same with three directions.
 (the_weight_if_headings_do_not_count) with two directions, if two ways meet at a place whatever their
 headings, the weight from one start is 5, 33 and 213 after one, two and three records; with the heading
 counted it is 5, 25 and 157 (pass 63).
reading: under the rule a way's heading shows in the number it holds and in what it can go on to do. Two
 ways with one heading hold their sizes and one sign between them. Two ways with different headings hold
 numbers a turn apart.
not_claimed: which ways meet (the author's to rule); what is counted where two ways meet (not ruled; the
 weight here is the square of the sum, this seat's reading); anything on lines or planes with three
 directions (by machine only); that this is the ledger's rule; the speed of light.
-/
import Definitions.Def_APFPaper6_NumbersAtAHeading
import Definitions.Def_APFPaper6_PairsOfWays3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem heading_total_of_a_place_reading (t : ℕ) (f : ℤ × ℤ → ℤ) (a : ℤ × ℤ) (d : Dir4) :
    turnTotalH t (fun p _ => f p) a d = turnTotalD t f a d := by
  induction t generalizing a d with
  | zero => rfl
  | succ k ih => simp only [turnTotalH, turnTotalD, ih]

theorem the_number_at_a_heading_lies_on_one_line (t : ℕ) (f : ℤ × ℤ → Dir4 → ℤ) (a : ℤ × ℤ)
    (s e : Dir4) (hf : ∀ p d, d ≠ e → f p d = 0) :
    OnLine (lineIndex s e) (turnTotalH t f a s) := by
  induction t generalizing a s with
  | zero =>
    cases s <;> cases e <;> simp [turnTotalH, OnLine, lineIndex, headingIndex, hf]
  | succ k ih =>
    have hs := ih (stepTo a (moveDir Move.straight s)) (moveDir Move.straight s)
    have hl := ih (stepTo a (moveDir Move.left s)) (moveDir Move.left s)
    have hr := ih (stepTo a (moveDir Move.right s)) (moveDir Move.right s)
    cases s <;> cases e <;>
      · simp [turnTotalH, sum3, gmul, moveNum, moveDir, OnLine, lineIndex, headingIndex] at hs hl hr ⊢
        omega

theorem a_number_on_two_lines_is_nothing (j k : ℕ) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (z : ℤ × ℤ) (h1 : OnLine j z) (h2 : OnLine k z) : z = (0, 0) := by
  have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have ek : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  obtain ⟨z1, z2⟩ := z
  rcases ej with rfl | rfl | rfl | rfl <;> rcases ek with rfl | rfl | rfl | rfl <;>
    simp [OnLine] at h1 h2 hjk ⊢ <;> omega

theorem the_pair_number_lies_on_the_line_of_the_turn_between (j k : ℕ) (hj : j < 4) (hk : k < 4)
    (z w : ℤ × ℤ) (h1 : OnLine j z) (h2 : OnLine k w) :
    OnLine ((k + 4 - j) % 4) (gmul (gconj z) w) := by
  have ej : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have ek : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  rcases ej with rfl | rfl | rfl | rfl <;> rcases ek with rfl | rfl | rfl | rfl <;>
    simp [OnLine] at h1 h2 ⊢ <;> subst h1 <;> subst h2 <;> simp [gmul, gconj]

theorem two_numbers_on_one_line_have_a_plain_pair_number (k : ℕ) (hk : k < 4) (z w : ℤ × ℤ)
    (h1 : OnLine k z) (h2 : OnLine k w) : (gmul (gconj z) w).2 = 0 := by
  have h := the_pair_number_lies_on_the_line_of_the_turn_between k k hk hk z w h1 h2
  have e : (k + 4 - k) % 4 = 0 := by omega
  rw [e] at h
  simpa [OnLine] using h

theorem headings_are_told_apart_by_what_comes_next (h g : Dir4) (hne : h ≠ g) :
    ∃ p : ℤ × ℤ,
      turnTotalD 1 (fun q => if q = p then 1 else 0) (0, 0) h ≠ (0, 0) ∧
        turnTotalD 1 (fun q => if q = p then 1 else 0) (0, 0) g = (0, 0) := by
  cases h <;> cases g <;>
    first
      | exact absurd rfl hne
      | exact ⟨(1, 0), by decide⟩
      | exact ⟨(-1, 0), by decide⟩
      | exact ⟨(0, 1), by decide⟩
      | exact ⟨(0, -1), by decide⟩

theorem the_weight_if_headings_do_not_count :
    pairTotalPlace 1 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (5, 0) ∧
      pairTotalPlace 2 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (33, 0) ∧
      pairTotalPlace 3 (fun _ => 1) (0, 0) (0, 0) Dir4.east Dir4.east = (213, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end APFPaper6.TurnRule

namespace APFPaper6.TurnRule3

theorem headings3_are_told_apart_by_what_comes_next (h g : Heading) (hne : h ≠ g) :
    ∃ p : V3,
      turnTotal6 1 (fun q => if q = p then 1 else 0) ⟨0, 0, 0⟩ h ≠ ⟨0, 0, 0, 0⟩ ∧
        turnTotal6 1 (fun q => if q = p then 1 else 0) ⟨0, 0, 0⟩ g = ⟨0, 0, 0, 0⟩ := by
  cases h <;> cases g <;>
    first
      | exact absurd rfl hne
      | exact ⟨⟨1, 0, 0⟩, by decide⟩
      | exact ⟨⟨-1, 0, 0⟩, by decide⟩
      | exact ⟨⟨0, 1, 0⟩, by decide⟩
      | exact ⟨⟨0, -1, 0⟩, by decide⟩
      | exact ⟨⟨0, 0, 1⟩, by decide⟩
      | exact ⟨⟨0, 0, -1⟩, by decide⟩

end APFPaper6.TurnRule3
