/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_what_is_held_at_a_mark_is_the_records_and_the_kind
title: In the still world, what can follow tells the records apart: a reading, one turn and a reading, or two turns and a reading
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: Every statement is about the SUPPLIED still world (and, in the last file, the SUPPLIED mark world). Nothing is
 derived from the inputs. The form of the reduced B06 is the proposed form on file, PROPOSED_NOT_CERTIFIED. Theorem
 names are kept as in the mark world's files; here they are said of the still world, in namespace APFOne.StillWorld.
statement: in words.
 1. The kind lemmas on numbers, and the three readings that can follow, as in the mark world's file.
 2. What can follow tells the records apart: raw states of one held state have the same six records.
 3. The mark world's theorems on kinds after turns, and on what a word that keeps no record erases, are left out:
    in the still world the turn does not move what is held.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheStillWorldKindOfWhatIsHeldAtAMark
import Theorems.Thm_APFOne_the_still_world_a_mark_and_a_making_at_a_place
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.StillWorld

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

end APFOne.StillWorld
