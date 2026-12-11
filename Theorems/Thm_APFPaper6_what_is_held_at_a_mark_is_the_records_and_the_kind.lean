/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind
title: What can follow a raw state at a place with three marks depends on its six records and on its kind, and on nothing else: a context has finitely many held states, each with raw states without end; a number and its reverse are one held state; and a word that keeps no record erases nothing held
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 1d7c1543423d69cd3ac996740a7d66026262145cd966a36dc680a5c76697ab2e), kept in Old/ as
 Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind_pre-restating_v189_2026-11-21.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed,
 not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 22 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 3 of the
 22 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
 reading or a supplied world. This entry does not say that any of them is the form of an input.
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
source: CONSULTED FIRST. As listed in Def_APFPaper6_KindOfWhatIsHeldAtAMark. The forms FinitelyManyHeld
 and NoFreeWordErases are the pull-back seat's, of its passes 129 and 127; they sit in files that are in
 no bundle, so they are written out here and not imported. This seat's
 Thm_APFPaper6_a_mark_and_a_making_at_a_place.
status: PROVED of a SUPPLIED world. No declared input is consumed in its declared form.
consumes_inputs: none.
statement:
 - (a_side_is_shut_iff_it_is_not_open, three_turns_leave_each_side_shut_or_open_as_it_was,
   the_kind_after_a_turn_is_the_kind_moved_on_one_mark, the_kind_after_a_making) the kind under the turn
   and under a making. After a making one side only is shut, of the six.
 - (a_fragment_runs_alike_on_states_alike, what_can_run_depends_only_on_the_records_and_the_kind,
   states_alike_in_records_and_kind_are_one_held_state) raw states with the same six records and the
   same kind have the same continuation class.
 - (a_reading_can_follow_iff, a_reading_after_one_turn_can_follow_iff,
   a_reading_after_two_turns_can_follow_iff, a_gain_after_one_turn_can_follow_iff,
   a_gain_after_two_turns_can_follow_iff, what_can_follow_tells_the_records_apart,
   what_can_follow_tells_the_kinds_apart) and what can follow tells the records and the kinds apart.
 - (what_is_held_at_a_mark_is_the_records_and_the_kind) so two raw states are one held state exactly
   when they have the same six records and the same kind.
 - (a_context_has_finitely_many_held_states) the form of pass 129, written out: the continuation classes
   of a context are finitely many.
 - (a_multiple_is_of_the_same_kind, a_number_and_its_multiples_are_one_held_state,
   the_reverse_is_the_same_held_state, raw_states_without_end_are_one_held_state) a number and its
   multiples, its reverse among them, are one held state; so a held state has raw states without end.
 - (the_sign_of_one_part_against_another_is_told_apart) the sign of one part against another IS told
   apart by what can follow.
 - (a_side_after_turns_is_shut_iff, two_sides_are_shut_only_where_nothing_is_held) of the six sides, two
   are shut only where nothing is held. So a kind is: nothing held; wholly on one of the six headings;
   or on none of them.
 - (a_word_that_keeps_no_record_erases_nothing_held, no_word_that_keeps_no_record_erases) the form of
   pass 127, written out, and for a word between two contexts as well.
not claimed: that the weights of the parts are told apart by what can follow. They are NOT: by
 a_multiple_is_of_the_same_kind and the six tests, what can follow sees only which of six sums of parts
 are nought. How often a side is gained is not said in this world. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_KindOfWhatIsHeldAtAMark
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-! ### The kind under the turn and under a making -/

/-- A side is shut exactly when it is not open. -/
theorem a_side_is_shut_iff_it_is_not_open (s : Bool) (q : Num4) :
    shutOn s q = false ↔ SideOpen s q := by
  cases s
  · show decide (q.y = 0 ∧ q.z = 0) = false ↔ (q.y ≠ 0 ∨ q.z ≠ 0)
    rw [decide_eq_false_iff_not]
    constructor
    · intro h
      by_contra hn
      exact h ⟨by by_contra h'; exact hn (Or.inl h'), by by_contra h'; exact hn (Or.inr h')⟩
    · rintro (h | h) ⟨h1, h2⟩
      · exact h h1
      · exact h h2
  · show decide (q.r = 0 ∧ q.x = 0) = false ↔ (q.r ≠ 0 ∨ q.x ≠ 0)
    rw [decide_eq_false_iff_not]
    constructor
    · intro h
      by_contra hn
      exact h ⟨by by_contra h'; exact hn (Or.inl h'), by by_contra h'; exact hn (Or.inr h')⟩
    · rintro (h | h) ⟨h1, h2⟩
      · exact h h1
      · exact h h2

/-- Two answers are the same when they are no together. -/
theorem two_answers_are_the_same_when_no_together (a b : Bool) (h : a = false ↔ b = false) :
    a = b := by
  cases a <;> cases b <;> simp_all

/-- Three turns leave each side shut or open as it was. -/
theorem three_turns_leave_each_side_shut_or_open_as_it_was (s : Bool) (q : Num4) :
    shutOn s (relay (relay (relay q))) = shutOn s q :=
  two_answers_are_the_same_when_no_together _ _
    ((a_side_is_shut_iff_it_is_not_open s _).trans
      ((a_round_of_the_three_axes_keeps_which_sides_are_open s q).trans
        (a_side_is_shut_iff_it_is_not_open s q).symm))

/-- Every mark, counted from the present one, is this one, the next, or the one after. -/
theorem every_mark_counted_from_here (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  revert j
  decide

/-- The kind after a turn is the kind moved on one mark. -/
theorem the_kind_after_a_turn_is_the_kind_moved_on_one_mark (q : Num4) (j : Fin 3) (s : Bool) :
    kindOf (relay q) (j, s) = kindOf q (j + 1, s) := by
  rcases every_mark_counted_from_here j with rfl | rfl | rfl
  · rfl
  · rfl
  · exact three_turns_leave_each_side_shut_or_open_as_it_was s q

/-- Each of the six sides, said in the parts. -/
theorem a_side_after_turns_is_shut_iff (q : Num4) :
    (kindOf q (0, true) = true ↔ q.r = 0 ∧ q.x = 0) ∧
      (kindOf q (0, false) = true ↔ q.y = 0 ∧ q.z = 0) ∧
      (kindOf q (1, true) = true ↔ q.r - q.z = 0 ∧ q.x + q.y = 0) ∧
      (kindOf q (1, false) = true ↔ q.r + q.z = 0 ∧ q.x - q.y = 0) ∧
      (kindOf q (2, true) = true ↔ q.r - q.z - (q.x - q.y) = 0 ∧ q.x + q.y + (q.r + q.z) = 0) ∧
      (kindOf q (2, false) = true ↔ q.r - q.z + (q.x - q.y) = 0 ∧ q.x + q.y - (q.r + q.z) = 0) :=
  ⟨decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff⟩

/-- After a making one side only is shut, of the six: the other side of the mark made on. -/
theorem the_kind_after_a_making (s : Bool) (q : Num4) (h : SideOpen s q) :
    kindOf (partOn s q) = fun i => decide (i = ((0 : Fin 3), !s)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a_side_after_turns_is_shut_iff (partOn s q)
  funext i
  obtain ⟨j, t⟩ := i
  cases s
  · have h' : q.y ≠ 0 ∨ q.z ≠ 0 := h
    have e0 : kindOf (partOn false q) (0, true) = true := a1.mpr ⟨rfl, rfl⟩
    have e1 : kindOf (partOn false q) (0, false) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a2.mp hc
      have h1' : q.y = 0 := h1
      have h2' : q.z = 0 := h2
      rcases h' with h' | h' <;> contradiction
    have e2 : kindOf (partOn false q) (1, true) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a3.mp hc
      have h1' : (0 : ℤ) - q.z = 0 := h1
      have h2' : (0 : ℤ) + q.y = 0 := h2
      rcases h' with h' | h' <;> omega
    have e3 : kindOf (partOn false q) (1, false) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a4.mp hc
      have h1' : (0 : ℤ) + q.z = 0 := h1
      have h2' : (0 : ℤ) - q.y = 0 := h2
      rcases h' with h' | h' <;> omega
    have e4 : kindOf (partOn false q) (2, true) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a5.mp hc
      have h1' : (0 : ℤ) - q.z - (0 - q.y) = 0 := h1
      have h2' : (0 : ℤ) + q.y + (0 + q.z) = 0 := h2
      rcases h' with h' | h' <;> omega
    have e5 : kindOf (partOn false q) (2, false) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a6.mp hc
      have h1' : (0 : ℤ) - q.z + (0 - q.y) = 0 := h1
      have h2' : (0 : ℤ) + q.y - (0 + q.z) = 0 := h2
      rcases h' with h' | h' <;> omega
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases t
    · rw [e1]; decide
    · rw [e0]; decide
    · rw [e3]; decide
    · rw [e2]; decide
    · rw [e5]; decide
    · rw [e4]; decide
  · have h' : q.r ≠ 0 ∨ q.x ≠ 0 := h
    have e0 : kindOf (partOn true q) (0, true) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a1.mp hc
      have h1' : q.r = 0 := h1
      have h2' : q.x = 0 := h2
      rcases h' with h' | h' <;> contradiction
    have e1 : kindOf (partOn true q) (0, false) = true := a2.mpr ⟨rfl, rfl⟩
    have e2 : kindOf (partOn true q) (1, true) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a3.mp hc
      have h1' : q.r - 0 = 0 := h1
      have h2' : q.x + 0 = 0 := h2
      rcases h' with h' | h' <;> omega
    have e3 : kindOf (partOn true q) (1, false) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a4.mp hc
      have h1' : q.r + 0 = 0 := h1
      have h2' : q.x - 0 = 0 := h2
      rcases h' with h' | h' <;> omega
    have e4 : kindOf (partOn true q) (2, true) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a5.mp hc
      have h1' : q.r - 0 - (q.x - 0) = 0 := h1
      have h2' : q.x + 0 + (q.r + 0) = 0 := h2
      rcases h' with h' | h' <;> omega
    have e5 : kindOf (partOn true q) (2, false) = false := by
      rw [← Bool.not_eq_true]; intro hc; obtain ⟨h1, h2⟩ := a6.mp hc
      have h1' : q.r - 0 + (q.x - 0) = 0 := h1
      have h2' : q.x + 0 - (q.r + 0) = 0 := h2
      rcases h' with h' | h' <;> omega
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases t
    · rw [e1]; decide
    · rw [e0]; decide
    · rw [e3]; decide
    · rw [e2]; decide
    · rw [e5]; decide
    · rw [e4]; decide

/-! ### What can follow depends only on the records and the kind -/

/-- A fragment that runs from a raw state runs from every raw state with the same records and the same
kind, and the two states it leaves have the same records and the same kind. -/
theorem a_fragment_runs_alike_on_states_alike {h k : Fin 3} (f : Fr h k) (x x' : St)
    (hrec : x.1 = x'.1) (hk : kindOf x.2 = kindOf x'.2) (hr : runs f x) :
    runs f x' ∧ (act f x).1 = (act f x').1 ∧ kindOf (act f x).2 = kindOf (act f x').2 := by
  cases f with
  | rd s =>
      refine ⟨?_, hrec, hk⟩
      show x'.1 (h, s) = true
      rw [← hrec]
      exact hr
  | mk s =>
      have ho : SideOpen s x.2 := hr
      have es : shutOn s x.2 = shutOn s x'.2 := congrFun hk (0, s)
      have ho' : SideOpen s x'.2 :=
        (a_side_is_shut_iff_it_is_not_open s x'.2).mp
          (es ▸ (a_side_is_shut_iff_it_is_not_open s x.2).mpr ho)
      refine ⟨ho', ?_, ?_⟩
      · show Function.update x.1 (h, s) true = Function.update x'.1 (h, s) true
        rw [hrec]
      · show kindOf (partOn s x.2) = kindOf (partOn s x'.2)
        rw [the_kind_after_a_making s _ ho, the_kind_after_a_making s _ ho']
  | cross =>
      refine ⟨trivial, hrec, ?_⟩
      show kindOf (relay x.2) = kindOf (relay x'.2)
      funext i
      obtain ⟨j, s⟩ := i
      rw [the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
        the_kind_after_a_turn_is_the_kind_moved_on_one_mark, hk]

/-- A word that runs from a raw state runs from every raw state with the same records and the same
kind. -/
theorem what_can_run_depends_only_on_the_records_and_the_kind : {g h : Fin 3} →
    (W : Word Fr g h) → ∀ x x' : St, x.1 = x'.1 → kindOf x.2 = kindOf x'.2 →
    (∃ y : St, Executes step W x y) → ∃ y' : St, Executes step W x' y'
  | _, _, Word.nil _, _, x', _, _, _ => ⟨x', rfl⟩
  | _, _, @Word.cons _ _ _ _ _ f w, x, x', hrec, hk, hex => by
      obtain ⟨y, y1, ⟨hr, e1⟩, hrest⟩ := hex
      obtain ⟨hr', a1, a2⟩ := a_fragment_runs_alike_on_states_alike f x x' hrec hk hr
      have hrest' : Executes step w (act f x) y := by
        rw [← e1]
        exact hrest
      obtain ⟨y', hy'⟩ :=
        what_can_run_depends_only_on_the_records_and_the_kind w (act f x) (act f x') a1 a2
          ⟨y, hrest'⟩
      exact ⟨y', act f x', ⟨hr', rfl⟩, hy'⟩

/-- Raw states with the same six records and the same kind are one held state: the same words can
follow them. -/
theorem states_alike_in_records_and_kind_are_one_held_state (g : Fin 3) (x x' : St)
    (hrec : x.1 = x'.1) (hk : kindOf x.2 = kindOf x'.2) : InClass g x = InClass g x' := by
  funext w
  apply propext
  constructor
  · rintro ⟨hex, hb⟩
    exact ⟨what_can_run_depends_only_on_the_records_and_the_kind w.2 x x' hrec hk hex, hb⟩
  · rintro ⟨hex, hb⟩
    exact ⟨what_can_run_depends_only_on_the_records_and_the_kind w.2 x' x hrec.symm hk.symm hex,
      hb⟩

/-! ### What can follow tells the records and the kinds apart -/

/-- A reading can follow exactly where its record reads true. -/
theorem a_reading_can_follow_iff (g : Fin 3) (s : Bool) (x : St) :
    InClass g x (readRec g s) ↔ x.1 (g, s) = true := by
  constructor
  · rintro ⟨⟨_, _, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro h
    exact ⟨⟨x, x, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- A reading after one turn can follow exactly where the record of the next mark reads true. -/
theorem a_reading_after_one_turn_can_follow_iff (g : Fin 3) (s : Bool) (x : St) :
    InClass g x (readAfterOne g s) ↔ x.1 (g + 1, s) = true := by
  constructor
  · rintro ⟨⟨_, y1, ⟨_, e1⟩, _, ⟨hr, _⟩, _⟩, _⟩
    rw [e1] at hr
    exact hr
  · intro h
    exact ⟨⟨_, act (Fr.cross g) x, ⟨trivial, rfl⟩, _, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- A reading after two turns can follow exactly where the record of the mark after the next reads
true. -/
theorem a_reading_after_two_turns_can_follow_iff (g : Fin 3) (s : Bool) (x : St) :
    InClass g x (readAfterTwo g s) ↔ x.1 (g + 1 + 1, s) = true := by
  constructor
  · rintro ⟨⟨_, y1, ⟨_, e1⟩, y2, ⟨_, e2⟩, _, ⟨hr, _⟩, _⟩, _⟩
    rw [e2, e1] at hr
    exact hr
  · intro h
    exact ⟨⟨_, act (Fr.cross g) x, ⟨trivial, rfl⟩, act (Fr.cross (g + 1)) (act (Fr.cross g) x),
      ⟨trivial, rfl⟩, _, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- A gain after one turn can follow exactly where that side is open after the turn. -/
theorem a_gain_after_one_turn_can_follow_iff (g : Fin 3) (s : Bool) (x : St) :
    InClass g x (gainAfterOne g s) ↔ SideOpen s (relay x.2) := by
  constructor
  · rintro ⟨⟨_, y1, ⟨_, e1⟩, _, ⟨hr, _⟩, _⟩, _⟩
    rw [e1] at hr
    exact hr
  · intro h
    exact ⟨⟨_, act (Fr.cross g) x, ⟨trivial, rfl⟩, _, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- A gain after two turns can follow exactly where that side is open after the two turns. -/
theorem a_gain_after_two_turns_can_follow_iff (g : Fin 3) (s : Bool) (x : St) :
    InClass g x (gainAfterTwo g s) ↔ SideOpen s (relay (relay x.2)) := by
  constructor
  · rintro ⟨⟨_, y1, ⟨_, e1⟩, y2, ⟨_, e2⟩, _, ⟨hr, _⟩, _⟩, _⟩
    rw [e2, e1] at hr
    exact hr
  · intro h
    exact ⟨⟨_, act (Fr.cross g) x, ⟨trivial, rfl⟩, act (Fr.cross (g + 1)) (act (Fr.cross g) x),
      ⟨trivial, rfl⟩, _, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- Every mark is the present one, the next, or the one after. -/
theorem every_mark_is_this_one_or_one_or_two_turns_on : ∀ g k : Fin 3, k = g ∨ k = g + 1 ∨ k = g + 1 + 1 := by
  decide

/-- What can follow tells the records apart: raw states of one held state have the same six records. -/
theorem what_can_follow_tells_the_records_apart (g : Fin 3) (x x' : St)
    (h : InClass g x = InClass g x') : x.1 = x'.1 := by
  funext r
  obtain ⟨k, s⟩ := r
  rcases every_mark_is_this_one_or_one_or_two_turns_on g k with rfl | rfl | rfl
  · have a := a_reading_can_follow_iff k s x
    rw [h] at a
    exact Bool.eq_iff_iff.mpr (a.symm.trans (a_reading_can_follow_iff k s x'))
  · have a := a_reading_after_one_turn_can_follow_iff g s x
    rw [h] at a
    exact Bool.eq_iff_iff.mpr (a.symm.trans (a_reading_after_one_turn_can_follow_iff g s x'))
  · have a := a_reading_after_two_turns_can_follow_iff g s x
    rw [h] at a
    exact Bool.eq_iff_iff.mpr (a.symm.trans (a_reading_after_two_turns_can_follow_iff g s x'))

/-- What can follow tells the kinds apart: raw states of one held state have the same kind. -/
theorem what_can_follow_tells_the_kinds_apart (g : Fin 3) (x x' : St)
    (h : InClass g x = InClass g x') : kindOf x.2 = kindOf x'.2 := by
  funext i
  obtain ⟨j, s⟩ := i
  rcases every_mark_counted_from_here j with rfl | rfl | rfl
  · have a := a_side_can_be_gained_iff g s x
    rw [h] at a
    exact two_answers_are_the_same_when_no_together _ _
      ((a_side_is_shut_iff_it_is_not_open s x.2).trans
        ((a.symm.trans (a_side_can_be_gained_iff g s x')).trans
          (a_side_is_shut_iff_it_is_not_open s x'.2).symm))
  · have a := a_gain_after_one_turn_can_follow_iff g s x
    rw [h] at a
    exact two_answers_are_the_same_when_no_together _ _
      ((a_side_is_shut_iff_it_is_not_open s (relay x.2)).trans
        ((a.symm.trans (a_gain_after_one_turn_can_follow_iff g s x')).trans
          (a_side_is_shut_iff_it_is_not_open s (relay x'.2)).symm))
  · have a := a_gain_after_two_turns_can_follow_iff g s x
    rw [h] at a
    exact two_answers_are_the_same_when_no_together _ _
      ((a_side_is_shut_iff_it_is_not_open s (relay (relay x.2))).trans
        ((a.symm.trans (a_gain_after_two_turns_can_follow_iff g s x')).trans
          (a_side_is_shut_iff_it_is_not_open s (relay (relay x'.2))).symm))

/-- What is held at a mark, as what can follow tells it: two raw states are one held state exactly when
they have the same six records and the same kind. -/
theorem what_is_held_at_a_mark_is_the_records_and_the_kind (g : Fin 3) (x x' : St) :
    InClass g x = InClass g x' ↔ x.1 = x'.1 ∧ kindOf x.2 = kindOf x'.2 :=
  ⟨fun h => ⟨what_can_follow_tells_the_records_apart g x x' h,
      what_can_follow_tells_the_kinds_apart g x x' h⟩,
    fun h => states_alike_in_records_and_kind_are_one_held_state g x x' h.1 h.2⟩

/-- A context has finitely many held states: the continuation classes of its raw states are finitely
many. The form of the pull-back seat's pass 129, written out. -/
theorem a_context_has_finitely_many_held_states (g : Fin 3) : (Set.range (InClass g)).Finite := by
  classical
  let F : (Rc → Bool) × (Fin 3 × Bool → Bool) → (WordFrom Fr g → Prop) := fun k =>
    if h : ∃ x : St, (x.1, kindOf x.2) = k then InClass g h.choose else fun _ => False
  refine (Set.Finite.image F Set.finite_univ).subset ?_
  rintro _ ⟨x, rfl⟩
  have hex : ∃ x0 : St, (x0.1, kindOf x0.2) = (x.1, kindOf x.2) := ⟨x, rfl⟩
  refine ⟨(x.1, kindOf x.2), Set.mem_univ _, ?_⟩
  show (if h : ∃ x0 : St, (x0.1, kindOf x0.2) = (x.1, kindOf x.2) then InClass g h.choose
    else fun _ => False) = InClass g x
  rw [dif_pos hex]
  have e := hex.choose_spec
  exact states_alike_in_records_and_kind_are_one_held_state g _ _ (Prod.mk.inj e).1
    (Prod.mk.inj e).2

/-! ### Multiples, the reverse, and the sign of one part against another -/

/-- The turn of a multiple is the multiple of the turn. -/
theorem the_turn_of_a_multiple_is_the_multiple_of_the_turn (n : ℤ) (q : Num4) :
    relay (nscale n q) = nscale n (relay q) := by
  ext <;> simp only [relay, nscale] <;> ring

/-- A multiple, not by nought, is shut where the number is. -/
theorem a_multiple_is_shut_where_the_number_is (n : ℤ) (hn : n ≠ 0) (s : Bool) (q : Num4) :
    shutOn s (nscale n q) = shutOn s q := by
  cases s
  · show decide (n * q.y = 0 ∧ n * q.z = 0) = decide (q.y = 0 ∧ q.z = 0)
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_eq_zero.mp h1).resolve_left hn, (mul_eq_zero.mp h2).resolve_left hn⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨mul_zero n, mul_zero n⟩
  · show decide (n * q.r = 0 ∧ n * q.x = 0) = decide (q.r = 0 ∧ q.x = 0)
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_eq_zero.mp h1).resolve_left hn, (mul_eq_zero.mp h2).resolve_left hn⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨mul_zero n, mul_zero n⟩

/-- A multiple, not by nought, is of the same kind. -/
theorem a_multiple_is_of_the_same_kind (n : ℤ) (hn : n ≠ 0) (q : Num4) :
    kindOf (nscale n q) = kindOf q := by
  funext i
  obtain ⟨j, s⟩ := i
  rcases every_mark_counted_from_here j with rfl | rfl | rfl
  · exact a_multiple_is_shut_where_the_number_is n hn s q
  · show shutOn s (relay (nscale n q)) = shutOn s (relay q)
    rw [the_turn_of_a_multiple_is_the_multiple_of_the_turn]
    exact a_multiple_is_shut_where_the_number_is n hn s (relay q)
  · show shutOn s (relay (relay (nscale n q))) = shutOn s (relay (relay q))
    rw [the_turn_of_a_multiple_is_the_multiple_of_the_turn,
      the_turn_of_a_multiple_is_the_multiple_of_the_turn]
    exact a_multiple_is_shut_where_the_number_is n hn s (relay (relay q))

/-- A number and its multiples, not by nought, are one held state. -/
theorem a_number_and_its_multiples_are_one_held_state (g : Fin 3) (rec : Rc → Bool) (n : ℤ)
    (hn : n ≠ 0) (q : Num4) : InClass g (rec, nscale n q) = InClass g (rec, q) :=
  states_alike_in_records_and_kind_are_one_held_state g _ _ rfl
    (a_multiple_is_of_the_same_kind n hn q)

/-- A number and its reverse are one held state: no word that can follow at the place tells them
apart. -/
theorem the_reverse_is_the_same_held_state (g : Fin 3) (rec : Rc → Bool) (q : Num4) :
    InClass g (rec, nscale (-1) q) = InClass g (rec, q) :=
  a_number_and_its_multiples_are_one_held_state g rec (-1) (by decide) q

/-- A held state has raw states without end. -/
theorem raw_states_without_end_are_one_held_state (g : Fin 3) (rec : Rc → Bool) :
    Function.Injective (fun n : ℕ => ((rec, (⟨(n : ℤ) + 1, 0, 0, 0⟩ : Num4)) : St)) ∧
      ∀ n : ℕ, InClass g (rec, (⟨(n : ℤ) + 1, 0, 0, 0⟩ : Num4)) =
        InClass g (rec, (⟨1, 0, 0, 0⟩ : Num4)) := by
  constructor
  · intro n m e
    have e1 : (⟨(n : ℤ) + 1, 0, 0, 0⟩ : Num4) = ⟨(m : ℤ) + 1, 0, 0, 0⟩ := (Prod.mk.inj e).2
    have e2 : (n : ℤ) + 1 = (m : ℤ) + 1 := congrArg Num4.r e1
    omega
  · intro n
    have e : (⟨(n : ℤ) + 1, 0, 0, 0⟩ : Num4) = nscale ((n : ℤ) + 1) ⟨1, 0, 0, 0⟩ := by
      ext <;> simp [nscale]
    rw [e]
    exact a_number_and_its_multiples_are_one_held_state g rec ((n : ℤ) + 1) (by omega) _

/-- The sign of one part against another is told apart by what can follow. -/
theorem the_sign_of_one_part_against_another_is_told_apart (g : Fin 3) (rec : Rc → Bool) :
    InClass g (rec, (⟨1, 0, 1, 0⟩ : Num4)) ≠ InClass g (rec, (⟨1, 0, -1, 0⟩ : Num4)) := by
  intro e
  have h : kindOf (⟨1, 0, 1, 0⟩ : Num4) (2, true) = kindOf (⟨1, 0, -1, 0⟩ : Num4) (2, true) :=
    congrFun (what_can_follow_tells_the_kinds_apart g _ _ e) (2, true)
  exact absurd h (by decide)

/-- Of the six sides, two are shut only where nothing is held. -/
theorem two_sides_are_shut_only_where_nothing_is_held (q : Num4) (i i' : Fin 3 × Bool)
    (hne : i ≠ i') (h : kindOf q i = true) (h' : kindOf q i' = true) : q = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a_side_after_turns_is_shut_iff q
  obtain ⟨j, s⟩ := i
  obtain ⟨j', s'⟩ := i'
  rcases every_mark_counted_from_here j with rfl | rfl | rfl <;>
    rcases every_mark_counted_from_here j' with rfl | rfl | rfl <;> cases s <;> cases s' <;>
    first
      | exact absurd rfl hne
      | (simp only [a1, a2, a3, a4, a5, a6] at h h'
         obtain ⟨h1, h2⟩ := h
         obtain ⟨h3, h4⟩ := h'
         ext <;> (show _ = (0 : ℤ)) <;> omega)

/-! ### A word that keeps no record erases nothing held -/

/-- Every mark counted from here is one on from another. -/
theorem every_mark_is_one_on_from_another : ∀ j : Fin 3, ∃ j0 : Fin 3, j0 + 1 = j := by
  decide

/-- A word that keeps no record erases nothing held: if the two raw states it leaves have the same
records and the same kind, so had the two it ran from. -/
theorem a_word_that_keeps_no_record_erases_nothing_held (k : Fin 3) : {g h : Fin 3} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x x' y y' : St, Executes step W x y → Executes step W x' y' →
      y'.1 = y.1 ∧ kindOf y'.2 = kindOf y.2 → x'.1 = x.1 ∧ kindOf x'.2 = kindOf x.2
  | _, _, Word.nil _, _, x, x', y, y', h, h', a => by
      have e : x = y := h
      have e' : x' = y' := h'
      rw [e, e']
      exact a
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, x', y, y', h, h', a => by
      obtain ⟨y1, hy1, hrest⟩ := h
      obtain ⟨y1', hy1', hrest'⟩ := h'
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih := a_word_that_keeps_no_record_erases_nothing_held k w hw y1 y1' y y' hrest hrest' a
      have e1 : y1 = act f x := hy1.2
      have e1' : y1' = act f x' := hy1'.2
      rw [e1, e1'] at ih
      cases f with
      | rd => exact absurd hf (Finset.singleton_ne_empty _)
      | mk => exact absurd hf (Finset.singleton_ne_empty _)
      | cross =>
          obtain ⟨i1, i2⟩ := ih
          have i1' : x'.1 = x.1 := i1
          have i2' : kindOf (relay x'.2) = kindOf (relay x.2) := i2
          refine ⟨i1', ?_⟩
          funext i
          obtain ⟨j, s⟩ := i
          obtain ⟨j0, rfl⟩ := every_mark_is_one_on_from_another j
          rw [← the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
            ← the_kind_after_a_turn_is_the_kind_moved_on_one_mark, i2']

/-- No word that keeps no record erases: if the two raw states it leaves are one held state, so were
the two it ran from. The form of the pull-back seat's pass 127, written out, and for a word between two
contexts as well as for a closed one. -/
theorem no_word_that_keeps_no_record_erases (g h : Fin 3) (W : Word Fr g h)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag g W = ∅) (x x' y y' : St)
    (hx : Executes step W x y) (hx' : Executes step W x' y') (e : InClass h y' = InClass h y) :
    InClass g x' = InClass g x := by
  have a := (what_is_held_at_a_mark_is_the_records_and_the_kind h y' y).mp e
  have b := a_word_that_keeps_no_record_erases_nothing_held g W hk x x' y y' hx hx' a
  exact (what_is_held_at_a_mark_is_the_records_and_the_kind g x' x).mpr b

end APFPaper6.MarkWorld
