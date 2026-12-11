/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_two_ways_at_a_place_as_a_world_with_records
title: Two ways at a place as a world with records, on the supplied joint: a turn of one way changes nothing in what the other can gain; what one way can gain after a gain of the other is, over the two gains, what it could gain before; on a pair the two ways are independent; an antisymmetric joint is not a pair; and B06's sentences on record-free processes hold
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 afa77704be4866a680d642d184fc02e61b0dad834d0b7b1502df20ae729b00e4), kept in Old/ as
 Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records_pre-restating_v189_2026-11-21.lean. No declaration
 is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not
 released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 50 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B01_DeclaredInput. B01: unchanged since
 2026-11-18.3. 3 of the 50 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts
 that type a sentence, a reading or a supplied world. This entry does not say that any of them is the form of
 an input.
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
source: CONSULTED FIRST. As listed in Def_APFPaper6_TwoWaysWorld. This seat's
 Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5 (pass 87) and
 Thm_APFPaper6_a_mark_and_a_making_at_a_place (pass 86). The pull-back seat's forms FreeOnWords and
 RecordedSideStill, in this tree with their bytes unchanged, imported.
status: PROVED of a SUPPLIED world on a SUPPLIED joint that is NOT RULED. No declared input is consumed.
 The eight declared forms are NOT checked of two ways. Nothing here says how often.
consumes_inputs: none.
statement:
 - (a_sum_of_two_squares_is_nought_iff, not_both_nought_iff, something_is_held_iff_a_side_is_open,
   a_side_of_a_multiple_is_open_iff, a_multiple_is_held_iff, the_part_on_a_side_is_held_iff)
 - (a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain,
   a_turn_of_the_second_way_changes_nothing_in_what_the_first_can_gain,
   what_the_second_way_can_gain_after_a_gain_of_the_first,
   what_the_first_way_can_gain_after_a_gain_of_the_second,
   on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides_second_way_first,
   the_turn_of_the_first_way_is_one_to_one, the_turn_of_the_second_way_is_one_to_one,
   gains_by_the_two_ways_can_be_made_in_either_order) one way and the other, on joints.
 - (a_gain_by_the_first_way_on_a_pair, a_gain_by_the_second_way_on_a_pair,
   what_the_first_way_can_gain_on_a_pair, what_the_second_way_can_gain_on_a_pair,
   on_a_pair_a_gain_of_the_first_way_changes_nothing_for_the_second,
   an_antisymmetric_joint_is_not_a_pair, a_joint_on_opposite_sides_at_two_marks_is_antisymmetric)
   pairs, and the antisymmetric joints told by what can follow.
 - (in_budget, a_way_can_gain_a_side_iff, a_fragment_that_keeps_no_record_leaves_the_records,
   a_fragment_that_keeps_no_record_is_one_to_one, a_word_that_keeps_no_record_runs_everywhere,
   a_word_that_keeps_no_record_leaves_the_records, a_word_that_keeps_no_record_is_one_to_one,
   keeping_no_record_costs_nothing, the_recorded_side_is_still, no_side_is_gained_for_nothing) the
   world: bills, gains, and B06's sentences on record-free processes in the pull-back seat's forms.
 - (a_turn_of_one_way_changes_nothing_in_what_the_other_can_gain_next,
   after_a_gain_of_the_first_way_the_second_can_gain_what_it_could,
   after_a_gain_of_the_second_way_the_first_can_gain_what_it_could,
   on_an_antisymmetric_joint_after_one_way_gains_a_side_the_other_can_gain_only_the_other,
   on_an_antisymmetric_joint_after_the_second_way_gains_a_side_the_first_can_gain_only_the_other,
   what_can_follow_at_two_marks_tells_an_antisymmetric_joint,
   two_makings_by_the_two_ways_can_be_made_in_either_order) the same, said of continuation classes.
not claimed: that two things at a place hold such a joint; the eight declared forms of two ways; how
 often. What is typed is which sides CAN be gained, never how often one is. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysWorld
import Definitions.Def_APFB06_FreeOnWords
import Definitions.Def_APFPaper5_K2_RecordedSideStill
import Theorems.Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper5.K2

namespace APFPaper6.TwoWays

/-! ### Whole numbers -/

theorem a_sum_of_two_squares_is_nought_iff (m n : ℤ) : m ^ 2 + n ^ 2 = 0 ↔ m = 0 ∧ n = 0 := by
  constructor
  · intro h
    have hm : m ^ 2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hn : n ^ 2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    exact ⟨(pow_eq_zero_iff two_ne_zero).mp hm, (pow_eq_zero_iff two_ne_zero).mp hn⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem not_both_nought_iff (m n : ℤ) : (m ≠ 0 ∨ n ≠ 0) ↔ m ^ 2 + n ^ 2 ≠ 0 := by
  have h := a_sum_of_two_squares_is_nought_iff m n
  constructor
  · intro hmn e
    obtain ⟨h1, h2⟩ := h.mp e
    rcases hmn with h' | h'
    · exact h' h1
    · exact h' h2
  · intro hne
    by_contra hc
    apply hne
    apply h.mpr
    constructor
    · by_contra h1
      exact hc (Or.inl h1)
    · by_contra h2
      exact hc (Or.inr h2)

theorem no_side_is_open_where_nothing_is_held (t : Bool) :
    ¬ MarkWorld.SideOpen t (⟨0, 0, 0, 0⟩ : Num4) := by
  cases t <;> simp [MarkWorld.SideOpen]

/-- Something is held exactly when a side is open. -/
theorem something_is_held_iff_a_side_is_open (q : Num4) :
    q ≠ ⟨0, 0, 0, 0⟩ ↔ MarkWorld.SideOpen true q ∨ MarkWorld.SideOpen false q := by
  constructor
  · exact MarkWorld.some_side_can_be_gained q
  · rintro (h | h) e
    · rw [e] at h
      exact no_side_is_open_where_nothing_is_held true h
    · rw [e] at h
      exact no_side_is_open_where_nothing_is_held false h

/-- A side of a multiple is open exactly when the multiplier is not nought and that side of the number
is open. -/
theorem a_side_of_a_multiple_is_open_iff (c1 c2 : ℤ) (t : Bool) (b : Num4) :
    MarkWorld.SideOpen t (cmul c1 c2 b) ↔ (c1 ≠ 0 ∨ c2 ≠ 0) ∧ MarkWorld.SideOpen t b := by
  cases t
  · have key : (c1 * b.y - c2 * b.z) ^ 2 + (c1 * b.z + c2 * b.y) ^ 2 =
        (c1 ^ 2 + c2 ^ 2) * (b.y ^ 2 + b.z ^ 2) := by ring
    show (c1 * b.y - c2 * b.z ≠ 0 ∨ c1 * b.z + c2 * b.y ≠ 0) ↔
      (c1 ≠ 0 ∨ c2 ≠ 0) ∧ (b.y ≠ 0 ∨ b.z ≠ 0)
    rw [not_both_nought_iff, not_both_nought_iff c1 c2, not_both_nought_iff b.y b.z, key,
      mul_ne_zero_iff]
  · have key : (c1 * b.r - c2 * b.x) ^ 2 + (c1 * b.x + c2 * b.r) ^ 2 =
        (c1 ^ 2 + c2 ^ 2) * (b.r ^ 2 + b.x ^ 2) := by ring
    show (c1 * b.r - c2 * b.x ≠ 0 ∨ c1 * b.x + c2 * b.r ≠ 0) ↔
      (c1 ≠ 0 ∨ c2 ≠ 0) ∧ (b.r ≠ 0 ∨ b.x ≠ 0)
    rw [not_both_nought_iff, not_both_nought_iff c1 c2, not_both_nought_iff b.r b.x, key,
      mul_ne_zero_iff]

/-- A multiple is held exactly when the multiplier is not nought and the number is held. -/
theorem a_multiple_is_held_iff (c1 c2 : ℤ) (b : Num4) :
    cmul c1 c2 b ≠ ⟨0, 0, 0, 0⟩ ↔ (c1 ≠ 0 ∨ c2 ≠ 0) ∧ b ≠ ⟨0, 0, 0, 0⟩ := by
  rw [something_is_held_iff_a_side_is_open, something_is_held_iff_a_side_is_open b,
    a_side_of_a_multiple_is_open_iff, a_side_of_a_multiple_is_open_iff]
  tauto

/-- The part on a side is held exactly when that side is open. -/
theorem the_part_on_a_side_is_held_iff (s : Bool) (a : Num4) :
    MarkWorld.partOn s a ≠ ⟨0, 0, 0, 0⟩ ↔ MarkWorld.SideOpen s a := by
  constructor
  · intro h
    by_contra hn
    apply h
    cases s
    · have hy : a.y = 0 := by
        by_contra h'
        exact hn (Or.inl h')
      have hz : a.z = 0 := by
        by_contra h'
        exact hn (Or.inr h')
      show (⟨0, 0, a.y, a.z⟩ : Num4) = ⟨0, 0, 0, 0⟩
      rw [hy, hz]
    · have hr : a.r = 0 := by
        by_contra h'
        exact hn (Or.inl h')
      have hx : a.x = 0 := by
        by_contra h'
        exact hn (Or.inr h')
      show (⟨a.r, a.x, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩
      rw [hr, hx]
  · intro h e
    have h' := (MarkWorld.at_a_marks_own_place_one_side_only s a h).1
    rw [e] at h'
    exact no_side_is_open_where_nothing_is_held s h'

/-! ### One way and the other, on joints -/

/-- A turn of the first way changes nothing in what the second way can gain. -/
theorem a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain (t : Bool)
    (J : Joint2) : secondOpen t (turnFirst J) ↔ secondOpen t J := by
  cases t
  · show ((1 * J.1.y - 0 * J.1.z + (0 * J.2.y - 1 * J.2.z) ≠ 0 ∨
        1 * J.1.z + 0 * J.1.y + (0 * J.2.z + 1 * J.2.y) ≠ 0) ∨
      (1 * J.1.y - 0 * J.1.z + (0 * J.2.y - -1 * J.2.z) ≠ 0 ∨
        1 * J.1.z + 0 * J.1.y + (0 * J.2.z + -1 * J.2.y) ≠ 0)) ↔
      ((J.1.y ≠ 0 ∨ J.1.z ≠ 0) ∨ (J.2.y ≠ 0 ∨ J.2.z ≠ 0))
    constructor <;> intro h <;> omega
  · show ((1 * J.1.r - 0 * J.1.x + (0 * J.2.r - 1 * J.2.x) ≠ 0 ∨
        1 * J.1.x + 0 * J.1.r + (0 * J.2.x + 1 * J.2.r) ≠ 0) ∨
      (1 * J.1.r - 0 * J.1.x + (0 * J.2.r - -1 * J.2.x) ≠ 0 ∨
        1 * J.1.x + 0 * J.1.r + (0 * J.2.x + -1 * J.2.r) ≠ 0)) ↔
      ((J.1.r ≠ 0 ∨ J.1.x ≠ 0) ∨ (J.2.r ≠ 0 ∨ J.2.x ≠ 0))
    constructor <;> intro h <;> omega

/-- A turn of the second way changes nothing in what the first way can gain. -/
theorem a_turn_of_the_second_way_changes_nothing_in_what_the_first_can_gain (s : Bool)
    (J : Joint2) : firstOpen s (turnSecond J) ↔ firstOpen s J := by
  have hz : MarkWorld.relay (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := rfl
  have key : ∀ q : Num4, MarkWorld.relay q ≠ ⟨0, 0, 0, 0⟩ ↔ q ≠ ⟨0, 0, 0, 0⟩ := by
    intro q
    constructor
    · intro h e
      apply h
      rw [e, hz]
    · intro h e
      apply h
      apply MarkWorld.the_turn_to_the_next_axis_sends_different_numbers_to_different_numbers
      rw [e, hz]
  cases s
  · exact key J.2
  · exact key J.1

/-- What the second way can gain after a gain of the first is, over the two gains, what it could gain
before. -/
theorem what_the_second_way_can_gain_after_a_gain_of_the_first (t : Bool) (J : Joint2) :
    secondOpen t J ↔ ∃ s : Bool, firstOpen s J ∧ secondOpen t (gainFirst s J) := by
  constructor
  · rintro (h | h)
    · refine ⟨true, ?_, Or.inl h⟩
      rw [show firstOpen true J = (J.1 ≠ ⟨0, 0, 0, 0⟩) from rfl, something_is_held_iff_a_side_is_open]
      cases t
      · exact Or.inr h
      · exact Or.inl h
    · refine ⟨false, ?_, Or.inr h⟩
      rw [show firstOpen false J = (J.2 ≠ ⟨0, 0, 0, 0⟩) from rfl,
        something_is_held_iff_a_side_is_open]
      cases t
      · exact Or.inr h
      · exact Or.inl h
  · rintro ⟨s, _, h⟩
    cases s
    · rcases h with h | h
      · exact absurd h (no_side_is_open_where_nothing_is_held t)
      · exact Or.inr h
    · rcases h with h | h
      · exact Or.inl h
      · exact absurd h (no_side_is_open_where_nothing_is_held t)

/-- The same with the ways exchanged: what the first way can gain after a gain of the second is, over
the two gains, what it could gain before. -/
theorem what_the_first_way_can_gain_after_a_gain_of_the_second (s : Bool) (J : Joint2) :
    firstOpen s J ↔ ∃ t : Bool, secondOpen t J ∧ firstOpen s (gainSecond t J) := by
  cases s
  · show J.2 ≠ ⟨0, 0, 0, 0⟩ ↔
      ∃ t : Bool, secondOpen t J ∧ MarkWorld.partOn t J.2 ≠ ⟨0, 0, 0, 0⟩
    constructor
    · intro h
      rcases (something_is_held_iff_a_side_is_open J.2).mp h with h' | h'
      · exact ⟨true, Or.inr h', (the_part_on_a_side_is_held_iff true J.2).mpr h'⟩
      · exact ⟨false, Or.inr h', (the_part_on_a_side_is_held_iff false J.2).mpr h'⟩
    · rintro ⟨t, _, h⟩
      have h' := (the_part_on_a_side_is_held_iff t J.2).mp h
      apply (something_is_held_iff_a_side_is_open J.2).mpr
      cases t
      · exact Or.inr h'
      · exact Or.inl h'
  · show J.1 ≠ ⟨0, 0, 0, 0⟩ ↔
      ∃ t : Bool, secondOpen t J ∧ MarkWorld.partOn t J.1 ≠ ⟨0, 0, 0, 0⟩
    constructor
    · intro h
      rcases (something_is_held_iff_a_side_is_open J.1).mp h with h' | h'
      · exact ⟨true, Or.inl h', (the_part_on_a_side_is_held_iff true J.1).mpr h'⟩
      · exact ⟨false, Or.inl h', (the_part_on_a_side_is_held_iff false J.1).mpr h'⟩
    · rintro ⟨t, _, h⟩
      have h' := (the_part_on_a_side_is_held_iff t J.1).mp h
      apply (something_is_held_iff_a_side_is_open J.1).mpr
      cases t
      · exact Or.inr h'
      · exact Or.inl h'

/-- On an antisymmetric joint the two ways are on opposite sides whichever gains first: here the second
way gains first. -/
theorem on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides_second_way_first (J : Joint2)
    (h : IsAnti J) (t : Bool) :
    secondOpen t J ∧ firstOpen (!t) (gainSecond t J) ∧ ¬ firstOpen t (gainSecond t J) := by
  obtain ⟨c1, c2, hc, rfl⟩ := h
  have hP : MarkWorld.SideOpen false (cmul c1 c2 (⟨0, 0, 1, 0⟩ : Num4)) :=
    (a_side_of_a_multiple_is_open_iff c1 c2 false ⟨0, 0, 1, 0⟩).mpr
      ⟨hc, Or.inl (by norm_num : (1 : ℤ) ≠ 0)⟩
  have hQ : MarkWorld.SideOpen true (cmul c1 c2 (⟨-1, 0, 0, 0⟩ : Num4)) :=
    (a_side_of_a_multiple_is_open_iff c1 c2 true ⟨-1, 0, 0, 0⟩).mpr
      ⟨hc, Or.inl (by norm_num : (-1 : ℤ) ≠ 0)⟩
  have hnP : ¬ MarkWorld.SideOpen true (cmul c1 c2 (⟨0, 0, 1, 0⟩ : Num4)) := by
    intro h
    have h' : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 :=
      ((a_side_of_a_multiple_is_open_iff c1 c2 true ⟨0, 0, 1, 0⟩).mp h).2
    omega
  have hnQ : ¬ MarkWorld.SideOpen false (cmul c1 c2 (⟨-1, 0, 0, 0⟩ : Num4)) := by
    intro h
    have h' : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 :=
      ((a_side_of_a_multiple_is_open_iff c1 c2 false ⟨-1, 0, 0, 0⟩).mp h).2
    omega
  cases t
  · exact ⟨Or.inl hP, (the_part_on_a_side_is_held_iff false _).mpr hP,
      fun h => hnQ ((the_part_on_a_side_is_held_iff false _).mp h)⟩
  · exact ⟨Or.inr hQ, (the_part_on_a_side_is_held_iff true _).mpr hQ,
      fun h => hnP ((the_part_on_a_side_is_held_iff true _).mp h)⟩

theorem the_turn_of_the_second_way_is_one_to_one : Function.Injective turnSecond := by
  intro J K e
  exact Prod.ext
    (MarkWorld.the_turn_to_the_next_axis_sends_different_numbers_to_different_numbers
      (Prod.mk.inj e).1)
    (MarkWorld.the_turn_to_the_next_axis_sends_different_numbers_to_different_numbers
      (Prod.mk.inj e).2)

theorem the_turn_of_the_first_way_is_one_to_one : Function.Injective turnFirst := by
  intro J K e
  have e1 := (Prod.mk.inj e).1
  have e2 := (Prod.mk.inj e).2
  have a1 := congrArg Num4.r e1
  have a2 := congrArg Num4.x e1
  have a3 := congrArg Num4.y e1
  have a4 := congrArg Num4.z e1
  have b1 := congrArg Num4.r e2
  have b2 := congrArg Num4.x e2
  have b3 := congrArg Num4.y e2
  have b4 := congrArg Num4.z e2
  simp only [cmul, nadd] at a1 a2 a3 a4 b1 b2 b3 b4
  refine Prod.ext ?_ ?_ <;> ext <;> omega

/-- Gains by the two ways, and turns of the two ways, can be made in either order. -/
theorem gains_by_the_two_ways_can_be_made_in_either_order (s t : Bool) (J : Joint2) :
    gainSecond t (gainFirst s J) = gainFirst s (gainSecond t J) ∧
      turnSecond (turnFirst J) = turnFirst (turnSecond J) ∧
      gainSecond t (turnFirst J) = turnFirst (gainSecond t J) ∧
      turnSecond (gainFirst s J) = gainFirst s (turnSecond J) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s <;> cases t <;> rfl
  · refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [turnSecond, turnFirst, actFirst, cmul, nadd, MarkWorld.relay] <;> ring
  · cases t <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp only [gainSecond, turnFirst, actFirst, cmul, nadd, MarkWorld.partOn] <;> ring
  · cases s <;> rfl

/-! ### Pairs -/

theorem a_gain_by_the_first_way_on_a_pair (s : Bool) (a b : Num4) :
    gainFirst s (pairOf a b) = pairOf (MarkWorld.partOn s a) b := by
  cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gainFirst, pairOf, cmul, MarkWorld.partOn] <;> ring

theorem a_gain_by_the_second_way_on_a_pair (t : Bool) (a b : Num4) :
    gainSecond t (pairOf a b) = pairOf a (MarkWorld.partOn t b) := by
  cases t <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [gainSecond, pairOf, cmul, MarkWorld.partOn] <;> ring

/-- On a pair the first way can gain a side exactly when that side of its own number is open and the
second way holds something. -/
theorem what_the_first_way_can_gain_on_a_pair (s : Bool) (a b : Num4) :
    firstOpen s (pairOf a b) ↔ MarkWorld.SideOpen s a ∧ b ≠ ⟨0, 0, 0, 0⟩ := by
  cases s
  · exact a_multiple_is_held_iff a.y a.z b
  · exact a_multiple_is_held_iff a.r a.x b

/-- On a pair the second way can gain a side exactly when the first way holds something and that side
of the second way's own number is open. -/
theorem what_the_second_way_can_gain_on_a_pair (t : Bool) (a b : Num4) :
    secondOpen t (pairOf a b) ↔ a ≠ ⟨0, 0, 0, 0⟩ ∧ MarkWorld.SideOpen t b := by
  show MarkWorld.SideOpen t (cmul a.r a.x b) ∨ MarkWorld.SideOpen t (cmul a.y a.z b) ↔ _
  rw [a_side_of_a_multiple_is_open_iff, a_side_of_a_multiple_is_open_iff,
    something_is_held_iff_a_side_is_open a]
  show ((a.r ≠ 0 ∨ a.x ≠ 0) ∧ MarkWorld.SideOpen t b) ∨ ((a.y ≠ 0 ∨ a.z ≠ 0) ∧ MarkWorld.SideOpen t b) ↔
    ((a.r ≠ 0 ∨ a.x ≠ 0) ∨ (a.y ≠ 0 ∨ a.z ≠ 0)) ∧ MarkWorld.SideOpen t b
  tauto

/-- On a pair a gain of the first way changes nothing in what the second can gain. -/
theorem on_a_pair_a_gain_of_the_first_way_changes_nothing_for_the_second (s t : Bool) (a b : Num4)
    (h : MarkWorld.SideOpen s a) :
    secondOpen t (gainFirst s (pairOf a b)) ↔ secondOpen t (pairOf a b) := by
  rw [a_gain_by_the_first_way_on_a_pair, what_the_second_way_can_gain_on_a_pair,
    what_the_second_way_can_gain_on_a_pair, the_part_on_a_side_is_held_iff,
    something_is_held_iff_a_side_is_open a]
  cases s
  · constructor
    · exact fun hh => ⟨Or.inr h, hh.2⟩
    · exact fun hh => ⟨h, hh.2⟩
  · constructor
    · exact fun hh => ⟨Or.inl h, hh.2⟩
    · exact fun hh => ⟨h, hh.2⟩

/-- An antisymmetric joint is not a pair. -/
theorem an_antisymmetric_joint_is_not_a_pair (J : Joint2) (h : IsAnti J) :
    ¬ ∃ a b : Num4, J = pairOf a b := by
  rintro ⟨a, b, rfl⟩
  obtain ⟨o1, _, n1⟩ := on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides _ h true
  obtain ⟨o2, p2, _⟩ := on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides _ h false
  have ha1 := ((what_the_first_way_can_gain_on_a_pair true a b).mp o1).1
  have ha2 := ((what_the_first_way_can_gain_on_a_pair false a b).mp o2).1
  have p2' : secondOpen true (gainFirst false (pairOf a b)) := p2
  rw [on_a_pair_a_gain_of_the_first_way_changes_nothing_for_the_second false true a b ha2] at p2'
  apply n1
  rw [on_a_pair_a_gain_of_the_first_way_changes_nothing_for_the_second true true a b ha1]
  exact p2'

/-- A joint that holds something, and on which the second way can never gain the side the first has
gained, at this mark and again after both ways are turned to their next marks, is antisymmetric. -/
theorem a_joint_on_opposite_sides_at_two_marks_is_antisymmetric (J : Joint2)
    (hJ : J ≠ (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))
    (h0 : ∀ s : Bool, ¬ secondOpen s (gainFirst s J))
    (h1 : ∀ s : Bool, ¬ secondOpen s (gainFirst s (turnSecond (turnFirst J)))) : IsAnti J := by
  have a := h0 true
  have b := h0 false
  have c := h1 true
  have d := h1 false
  simp only [secondOpen, gainFirst, turnSecond, turnFirst, actFirst, cmul, nadd, MarkWorld.relay,
    MarkWorld.SideOpen] at a b c d
  have e1 : J.1.r = 0 := by omega
  have e2 : J.1.x = 0 := by omega
  have e3 : J.2.y = 0 := by omega
  have e4 : J.2.z = 0 := by omega
  have e5 : J.2.r = -J.1.y := by omega
  have e6 : J.2.x = -J.1.z := by omega
  refine ⟨J.1.y, J.1.z, ?_, ?_⟩
  · by_contra hc
    apply hJ
    refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;> show _ = (0 : ℤ) <;> omega
  · refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
      simp only [jcmul, singlet, cmul] <;> omega

/-! ### The world -/

/-- Every word is in budget: there are twelve records. -/
theorem in_budget (g : Ctx) (w : WordFrom Fr g) : calibration g (resource g w) ≤ cap g := by
  have h : (keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card ≤ 12 :=
    le_trans (Finset.card_le_univ _) (by simp)
  show (((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : NNReal) ≤ 12
  exact_mod_cast h

/-- A way can gain a side exactly when that side is open for it. It depends on the joint and on
nothing else of the raw state. -/
theorem a_way_can_gain_a_side_iff (c : Ctx) (w s : Bool) (x : St) :
    InClass c x (gain c w s) ↔ sideOpen w s x.2 := by
  constructor
  · rintro ⟨⟨_, _, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro h
    exact ⟨⟨made c w s x, made c w s x, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- A fragment that keeps no record is a turn of one way: it runs everywhere and leaves the twelve
records. -/
theorem a_fragment_that_keeps_no_record_leaves_the_records {h k : Ctx} (f : Fr h k)
    (hf : kf f = ∅) (x : St) : runs f x ∧ (act f x).1 = x.1 := by
  cases f with
  | rd w s => exact absurd hf (Finset.singleton_ne_empty _)
  | mk w s => exact absurd hf (Finset.singleton_ne_empty _)
  | turn1 => exact ⟨trivial, rfl⟩
  | turn2 => exact ⟨trivial, rfl⟩

/-- A fragment that keeps no record is one to one. -/
theorem a_fragment_that_keeps_no_record_is_one_to_one {h k : Ctx} (f : Fr h k) (hf : kf f = ∅)
    (x x' : St) (e : act f x = act f x') : x = x' := by
  cases f with
  | rd w s => exact absurd hf (Finset.singleton_ne_empty _)
  | mk w s => exact absurd hf (Finset.singleton_ne_empty _)
  | turn1 =>
      have e' : ((x.1, turnFirst x.2) : St) = (x'.1, turnFirst x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (the_turn_of_the_first_way_is_one_to_one (Prod.mk.inj e').2)
  | turn2 =>
      have e' : ((x.1, turnSecond x.2) : St) = (x'.1, turnSecond x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (the_turn_of_the_second_way_is_one_to_one (Prod.mk.inj e').2)

/-- A word that keeps no record runs from every raw state. -/
theorem a_word_that_keeps_no_record_runs_everywhere (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x : St, ∃ y : St, Executes step W x y
  | _, _, Word.nil _, _, x => ⟨x, rfl⟩
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x => by
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      obtain ⟨y, hy⟩ := a_word_that_keeps_no_record_runs_everywhere k w hw (act f x)
      exact ⟨y, act f x, ⟨(a_fragment_that_keeps_no_record_leaves_the_records f hf x).1, rfl⟩, hy⟩

/-- A word that keeps no record leaves all twelve records reading as they read. -/
theorem a_word_that_keeps_no_record_leaves_the_records (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x y : St, Executes step W x y → y.1 = x.1
  | _, _, Word.nil _, _, x, y, h => by
      have e : x = y := h
      rw [e]
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, y, h => by
      obtain ⟨y1, hy1, hrest⟩ := h
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih := a_word_that_keeps_no_record_leaves_the_records k w hw y1 y hrest
      have e1 : y1 = act f x := hy1.2
      rw [e1] at ih
      exact ih.trans (a_fragment_that_keeps_no_record_leaves_the_records f hf x).2

/-- A word that keeps no record is one to one: it erases nothing held jointly. -/
theorem a_word_that_keeps_no_record_is_one_to_one (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x x' y : St, Executes step W x y → Executes step W x' y → x = x'
  | _, _, Word.nil _, _, x, x', y, h, h' => by
      have e : x = y := h
      have e' : x' = y := h'
      rw [e, e']
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, x', y, h, h' => by
      obtain ⟨y1, hy1, hrest⟩ := h
      obtain ⟨y1', hy1', hrest'⟩ := h'
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih : y1 = y1' := a_word_that_keeps_no_record_is_one_to_one k w hw y1 y1' y hrest hrest'
      have e1 : y1 = act f x := hy1.2
      have e1' : y1' = act f x' := hy1'.2
      exact a_fragment_that_keeps_no_record_is_one_to_one f hf x x' (by rw [← e1, ← e1', ih])

/-- A process that keeps no record costs nothing: B06's eleventh sentence, in the typed form on words. -/
theorem keeping_no_record_costs_nothing :
    APFB06.FreeOnWords (Rec := fun _ => Rc) resource calibration keptFrag := by
  intro g w hk
  show (((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : NNReal) = 0
  rw [hk, Finset.card_empty, Nat.cast_zero]

/-- B06's twelfth sentence, in the pull-back seat's typed form, for two ways: a closed word that keeps
no record leaves the side of every listed distinction as it was, whatever is listed. -/
theorem the_recorded_side_is_still (listed : (g : Ctx) → Finset (Bool × Bool)) :
    RecordedSideStill (Rec := fun _ => Rc) (Dn := fun _ => Bool × Bool) step keptFrag readSide
      listed := by
  intro g W x y d hk hex _
  have h := a_word_that_keeps_no_record_leaves_the_records g W hk x y hex
  show y.1 (recOf d.1 g d.2) = x.1 (recOf d.1 g d.2)
  rw [h]

/-- No side is gained for nothing. -/
theorem no_side_is_gained_for_nothing (listed : (g : Ctx) → Finset (Bool × Bool)) :
    NoFreeGain (Rec := fun _ => Rc) (Dn := fun _ => Bool × Bool) step keptFrag readSide listed := by
  intro g W x y d hk hex hd hx
  rw [the_recorded_side_is_still listed g W x y d hk hex hd]
  exact hx

/-! ### One way and the other, said of continuation classes -/

/-- A turn of one way changes nothing in what the other can gain next. -/
theorem a_turn_of_one_way_changes_nothing_in_what_the_other_can_gain_next (c : Ctx) (x : St)
    (t : Bool) :
    (InClass (c.1 + 1, c.2) (act (Fr.turn1 c) x) (gain (c.1 + 1, c.2) false t) ↔
        InClass c x (gain c false t)) ∧
      (InClass (c.1, c.2 + 1) (act (Fr.turn2 c) x) (gain (c.1, c.2 + 1) true t) ↔
        InClass c x (gain c true t)) := by
  constructor
  · rw [a_way_can_gain_a_side_iff, a_way_can_gain_a_side_iff]
    exact a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain t x.2
  · rw [a_way_can_gain_a_side_iff, a_way_can_gain_a_side_iff]
    exact a_turn_of_the_second_way_changes_nothing_in_what_the_first_can_gain t x.2

/-- The second way can gain a side exactly when, for some side the first way can gain, it can gain it
after the first way has. -/
theorem after_a_gain_of_the_first_way_the_second_can_gain_what_it_could (c : Ctx) (x : St)
    (t : Bool) :
    InClass c x (gain c false t) ↔
      ∃ s : Bool, InClass c x (gain c true s) ∧ InClass c (made c true s x) (gain c false t) := by
  rw [a_way_can_gain_a_side_iff]
  constructor
  · intro h
    obtain ⟨s, h1, h2⟩ := (what_the_second_way_can_gain_after_a_gain_of_the_first t x.2).mp h
    exact ⟨s, (a_way_can_gain_a_side_iff c true s x).mpr h1,
      (a_way_can_gain_a_side_iff c false t (made c true s x)).mpr h2⟩
  · rintro ⟨s, h1, h2⟩
    exact (what_the_second_way_can_gain_after_a_gain_of_the_first t x.2).mpr
      ⟨s, (a_way_can_gain_a_side_iff c true s x).mp h1,
        (a_way_can_gain_a_side_iff c false t (made c true s x)).mp h2⟩

/-- On an antisymmetric joint: the first way can gain either side; after it gains one, the second way
can gain the other side and cannot gain that one. -/
theorem on_an_antisymmetric_joint_after_one_way_gains_a_side_the_other_can_gain_only_the_other
    (c : Ctx) (x : St) (s : Bool) (h : IsAnti x.2) :
    InClass c x (gain c true s) ∧ InClass c (made c true s x) (gain c false (!s)) ∧
      ¬ InClass c (made c true s x) (gain c false s) := by
  obtain ⟨h1, h2, h3⟩ := on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides x.2 h s
  exact ⟨(a_way_can_gain_a_side_iff c true s x).mpr h1,
    (a_way_can_gain_a_side_iff c false (!s) (made c true s x)).mpr h2,
    fun hc => h3 ((a_way_can_gain_a_side_iff c false s (made c true s x)).mp hc)⟩

/-- The same with the ways exchanged. -/
theorem after_a_gain_of_the_second_way_the_first_can_gain_what_it_could (c : Ctx) (x : St)
    (s : Bool) :
    InClass c x (gain c true s) ↔
      ∃ t : Bool, InClass c x (gain c false t) ∧ InClass c (made c false t x) (gain c true s) := by
  rw [a_way_can_gain_a_side_iff]
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ := (what_the_first_way_can_gain_after_a_gain_of_the_second s x.2).mp h
    exact ⟨t, (a_way_can_gain_a_side_iff c false t x).mpr h1,
      (a_way_can_gain_a_side_iff c true s (made c false t x)).mpr h2⟩
  · rintro ⟨t, h1, h2⟩
    exact (what_the_first_way_can_gain_after_a_gain_of_the_second s x.2).mpr
      ⟨t, (a_way_can_gain_a_side_iff c false t x).mp h1,
        (a_way_can_gain_a_side_iff c true s (made c false t x)).mp h2⟩

/-- On an antisymmetric joint, with the second way gaining first: it can gain either side; after it
gains one, the first way can gain the other side and cannot gain that one. -/
theorem on_an_antisymmetric_joint_after_the_second_way_gains_a_side_the_first_can_gain_only_the_other
    (c : Ctx) (x : St) (t : Bool) (h : IsAnti x.2) :
    InClass c x (gain c false t) ∧ InClass c (made c false t x) (gain c true (!t)) ∧
      ¬ InClass c (made c false t x) (gain c true t) := by
  obtain ⟨h1, h2, h3⟩ :=
    on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides_second_way_first x.2 h t
  exact ⟨(a_way_can_gain_a_side_iff c false t x).mpr h1,
    (a_way_can_gain_a_side_iff c true (!t) (made c false t x)).mpr h2,
    fun hc => h3 ((a_way_can_gain_a_side_iff c true t (made c false t x)).mp hc)⟩

/-- The same said of continuation classes: if something is held, and the second way can never gain
next the side the first has just gained, at these marks and at the next marks of both, the joint is
antisymmetric. With the pass 87 theorem the other way round, that is what an antisymmetric joint is, as
what can follow tells it. -/
theorem what_can_follow_at_two_marks_tells_an_antisymmetric_joint (c : Ctx) (x : St)
    (hx : x.2 ≠ (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))
    (h0 : ∀ s : Bool, ¬ InClass c (made c true s x) (gain c false s))
    (h1 : ∀ s : Bool,
      ¬ InClass (c.1 + 1, c.2 + 1)
        (made (c.1 + 1, c.2 + 1) true s (act (Fr.turn2 (c.1 + 1, c.2)) (act (Fr.turn1 c) x)))
        (gain (c.1 + 1, c.2 + 1) false s)) : IsAnti x.2 := by
  apply a_joint_on_opposite_sides_at_two_marks_is_antisymmetric x.2 hx
  · intro s hs
    exact h0 s ((a_way_can_gain_a_side_iff c false s (made c true s x)).mpr hs)
  · intro s hs
    exact h1 s ((a_way_can_gain_a_side_iff (c.1 + 1, c.2 + 1) false s _).mpr hs)

/-- Two makings, one by each way, leave the same raw state in either order. -/
theorem two_makings_by_the_two_ways_can_be_made_in_either_order (c : Ctx) (s t : Bool) (x : St) :
    made c false t (made c true s x) = made c true s (made c false t x) := by
  have hne : recOf true c s ≠ recOf false c t := by
    intro e
    have e1 := (Prod.mk.inj e).1
    exact Bool.noConfusion e1
  refine Prod.ext ?_ ?_
  · show Function.update (Function.update x.1 (recOf true c s) true) (recOf false c t) true =
      Function.update (Function.update x.1 (recOf false c t) true) (recOf true c s) true
    exact Function.update_comm hne true true x.1
  · exact (gains_by_the_two_ways_can_be_made_in_either_order s t x.2).1

end APFPaper6.TwoWays
