/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_turn_rule_with_three_directions
title: With three directions of space the two rulings force the corner as they did with two: an eighth turn about the corner's axis, and no turning straight back; three corners that bring a heading back leave what is held a quarter turn about it; there are five ways on at each record, and two records of the table are four times one and five times none
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 d026fc18704545d8f6596ba43df530cd8cff2f29a2e0c0c9974ffb32bfa4bf02), kept in Old/ as
 Thm_APFPaper6_the_turn_rule_with_three_directions_pre-restating_v189_2026-11-21.lean. No declaration is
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 3 modules of the two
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
source: Def_APFPaper6_TurnRule3; Def_APFPaper6_TurnRule and Thm_APFPaper6_fully_round_forces_the_eighth_turn
 (pass 60). The author's rulings of 2026-11-19: 05:17 HST (once fully round is the reverse where two ways
 meet; recorded by the other seat) and 07:30 HST (a corner of a way is a quarter turn of what it holds;
 this seat's record). The other seat's ruling record of 06:59 HST (at one mark two ways hold their two
 profiles and one sign and nothing more), read; not used. Its pass 137 (eight places).
consumes_inputs: none.
statement: (qmul_weight) the weight of a product is the product of the weights. (along_squared) a number
 along a unit axis, squared. (an_eighth_about_an_axis_four_times_is_the_reverse) for a unit axis, four
 eighth turns about it are minus four. (fully_round_about_an_axis_is_the_reverse_iff) a number a + b
 along a unit axis, taken four times, is a whole number less than nothing exactly when a squared is b
 squared and a is not nothing. (turning_back_cancels_about_every_axis) the eighth turn about an axis taken
 twice, and the eighth turn the other way taken twice, total nothing. (three_corners_twist_a_quarter_about_the_heading)
 the corners about the third axis, then the first, then the second, in that order, are twice the eighth
 turn about the first. (corners_about_different_axes_do_not_change_places) the eighth turns about the
 first and second axes give different numbers in the two orders.
 (an_eighth_about_an_axis_doubles_the_weight). (turn3_count) the total of the numbers of the ways of t
 records is 5 to the t, with nothing in the other three parts. (table3_all_alike) the pattern with one at
 every heading comes back five times over. (table3_twice) for every pattern, two records are four times
 one record and five times none.
reading: nothing new is asked for three directions beyond numbers that can hold turns about three axes.
 The corner is forced as before. What is new is that a way can come back to its heading with what it
 holds turned about that heading. That is the eight places of the other seat's pass 137, reached here by
 corners.
not_claimed: that a way's number has four whole parts multiplied so (this seat's choice); the rate with
 three directions (by machine only: a third of a hop a record; see the note); the top of the table (by
 machine only); spin; the speed of light.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Definitions.Def_APFPaper6_TurnRule
import Theorems.Thm_APFPaper6_fully_round_forces_the_eighth_turn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem qmul_weight (p q : Num4) : weight (qmul p q) = weight p * weight q := by
  unfold weight qmul
  dsimp only
  ring

theorem along_squared (a b : ℤ) (n : V3) (hn : dot n n = 1) :
    qmul (along a b n) (along a b n) = along (a ^ 2 - b ^ 2) (2 * a * b) n := by
  unfold dot at hn
  unfold qmul along
  ext
  · dsimp only
    linear_combination (-b ^ 2) * hn
  · dsimp only
    ring
  · dsimp only
    ring
  · dsimp only
    ring

theorem along_fourth (a b : ℤ) (n : V3) (hn : dot n n = 1) :
    qmul (qmul (along a b n) (along a b n)) (qmul (along a b n) (along a b n)) =
      along ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) (4 * a * b * (a ^ 2 - b ^ 2)) n := by
  rw [along_squared a b n hn, along_squared _ _ n hn]
  unfold along
  ext <;> dsimp only <;> ring

/-- For a unit axis, four eighth turns about it are the reverse, four times over. -/
theorem an_eighth_about_an_axis_four_times_is_the_reverse (n : V3) (hn : dot n n = 1) :
    qmul (qmul (along 1 1 n) (along 1 1 n)) (qmul (along 1 1 n) (along 1 1 n)) = ⟨-4, 0, 0, 0⟩ := by
  rw [along_fourth 1 1 n hn]
  unfold along
  ext <;> dsimp only <;> ring

/-- Once fully round about an axis is the reverse exactly when the corner is an eighth turn about it. -/
theorem fully_round_about_an_axis_is_the_reverse_iff (a b : ℤ) (n : V3) (hn : dot n n = 1) :
    (∃ m : ℤ, 0 < m ∧
        qmul (qmul (along a b n) (along a b n)) (qmul (along a b n) (along a b n)) = ⟨-m, 0, 0, 0⟩) ↔
      (a ^ 2 = b ^ 2 ∧ a ≠ 0) := by
  have h2 := APFPaper6.TurnRule.fully_round_is_the_reverse_iff a b
  rw [APFPaper6.TurnRule.four_corners] at h2
  rw [← h2, along_fourth a b n hn]
  unfold dot at hn
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    unfold along at hr hx hy hz
    dsimp only at hr hx hy hz
    apply Prod.ext
    · exact hr
    · dsimp only
      linear_combination n.x * hx + n.y * hy + n.z * hz - (4 * a * b * (a ^ 2 - b ^ 2)) * hn
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, ?_⟩
    have h1 : (a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 = -m := (Prod.ext_iff.mp h).1
    have h3 : 4 * a * b * (a ^ 2 - b ^ 2) = 0 := (Prod.ext_iff.mp h).2
    unfold along
    ext
    · exact h1
    · dsimp only
      rw [h3]
      ring
    · dsimp only
      rw [h3]
      ring
    · dsimp only
      rw [h3]
      ring

/-- The two ways of turning straight back about an axis cancel. -/
theorem turning_back_cancels_about_every_axis (n : V3) (hn : dot n n = 1) :
    (qmul (along 1 1 n) (along 1 1 n)).r + (qmul (along 1 (-1) n) (along 1 (-1) n)).r = 0 ∧
      (qmul (along 1 1 n) (along 1 1 n)).x + (qmul (along 1 (-1) n) (along 1 (-1) n)).x = 0 ∧
      (qmul (along 1 1 n) (along 1 1 n)).y + (qmul (along 1 (-1) n) (along 1 (-1) n)).y = 0 ∧
      (qmul (along 1 1 n) (along 1 1 n)).z + (qmul (along 1 (-1) n) (along 1 (-1) n)).z = 0 := by
  rw [along_squared 1 1 n hn, along_squared 1 (-1) n hn]
  unfold along
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Three corners that bring the heading back leave what is held a quarter turn about the heading. -/
theorem three_corners_twist_a_quarter_about_the_heading :
    qmul (along 1 1 ⟨0, 1, 0⟩) (qmul (along 1 1 ⟨1, 0, 0⟩) (along 1 1 ⟨0, 0, 1⟩)) = ⟨2, 2, 0, 0⟩ := by
  unfold qmul along
  ext <;> norm_num

theorem corners_about_different_axes_do_not_change_places :
    qmul (along 1 1 ⟨1, 0, 0⟩) (along 1 1 ⟨0, 1, 0⟩) ≠
      qmul (along 1 1 ⟨0, 1, 0⟩) (along 1 1 ⟨1, 0, 0⟩) := by
  intro h
  have hz := congrArg Num4.z h
  unfold qmul along at hz
  norm_num at hz

theorem an_eighth_about_an_axis_doubles_the_weight (q : Num4) (n : V3) (hn : dot n n = 1) :
    weight (qmul q (along 1 1 n)) = 2 * weight q := by
  rw [qmul_weight]
  unfold dot at hn
  have hw : weight (along 1 1 n) = 2 := by
    unfold weight along
    dsimp only
    linear_combination hn
  rw [hw]
  ring

/-- Five ways on at each record. -/
theorem turn3_count (t : ℕ) (a h u v : V3) :
    turnTotal3 t (fun _ => 1) a h u v = ⟨5 ^ t, 0, 0, 0⟩ := by
  induction t generalizing a h u v with
  | zero => simp [turnTotal3]
  | succ k ih =>
    simp only [turnTotal3, ih]
    unfold plus5 qmul along
    ext <;> dsimp only <;> ring

theorem table3_all_alike :
    tableStep3 ⟨⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩ =
      ⟨⟨5, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩, ⟨5, 0, 0, 0⟩⟩ := by
  unfold tableStep3 plus5 qmul
  norm_num

/-- Two records are four times one record and five times none. -/
theorem table3_twice (x : Headings6) :
    tableStep3 (tableStep3 x) =
      ⟨fourPlusFive (tableStep3 x).px x.px, fourPlusFive (tableStep3 x).mx x.mx,
        fourPlusFive (tableStep3 x).py x.py, fourPlusFive (tableStep3 x).my x.my,
        fourPlusFive (tableStep3 x).pz x.pz, fourPlusFive (tableStep3 x).mz x.mz⟩ := by
  unfold tableStep3 fourPlusFive plus5 qmul
  ext <;> dsimp only <;> ring

end APFPaper6.TurnRule3
