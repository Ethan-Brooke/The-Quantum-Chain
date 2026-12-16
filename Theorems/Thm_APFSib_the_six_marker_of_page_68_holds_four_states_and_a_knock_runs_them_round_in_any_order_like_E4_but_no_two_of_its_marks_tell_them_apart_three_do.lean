/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_six_marker_of_page_68_holds_four_states_and_a_knock_runs_them_round_in_any_order_like_E4_but_no_two_of_its_marks_tell_them_apart_three_do
title: The six-marker of page 68 holds four states and a knock runs them round, in any order, as E4 does; but no
 two of its marks tell its held states apart (three do), and in a knock two of its marks can be unsettled at once
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 17:11 Pacific, "Yes", to this seat's offer of 16:35 (a direction; not a
 ruling). Used: the archive's sixStep and settle (Def_LawsOfForm_Modulator), and this packet's definitions.
status: PROVED (standard axioms). No definitions.
statement: in words.
 1. The six-marker is held at exactly four states, two at each input: sixHeld 0 and 2 at the unmarked input,
    1 and 3 at the marked.
 2. A knock runs them round in order: from held state p, with the input crossed, three steps of the step all at
    once reach held state p + 1; and mark 5 changes at every second knock, so it runs at half the input's rate.
 3. In any order too: every run of moves from held state p, with the input crossed, stays among sixKnockReach p,
    and if it settles it settles at held state p + 1.
 4. No two marks tell the four held states apart: for every two marks i and j, two different held states agree
    on both.
 5. So for every two marks there are two different held states, at some inputs, that agree on both marks.
 6. Three marks do: two held states that agree on marks 0, 1 and 2 are one state, at one input.
 7. In a knock two marks can be unsettled at once: from held state 0, one step after the input is crossed, marks
    0 and 3 would both turn.
note: What it shows, set beside the tree. For eightStep (E4, page 66): four held states (row 353); a knock from a
 settled state has one marker unsettled at a time (this seat's file of 6 December on E4 as written); and marks 3
 and 7 fix the held state (row 353), with exactly the pairs of one of marks 2 and 3 and one of marks 6 and 7
 doing so (row 419). Here the six-marker does the same job (statements 1 to 3) but cannot be read by two marks
 (statements 4 to 6), and its knock is not one marker at a time (statement 7). So the chain's two outputs, and the
 knock read as a quarter turn of two signs, rest on the drawing of page 66, not on halving alone. Not shown: that no
 other network does what E4 does with fewer marks (see this folder's search). No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSixMarkerOfPage68ItsFourHeldStatesInKnockOrderTheStatesAKnockPassesThroughAndOneMoveInAnyOrder
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.TwoModulators

open LawsOfForm

/-- 1. Held at exactly four states, two at each input. -/
theorem the_six_markers_held_states_are_four_two_at_each_input :
    ∀ (a : Bool) (s : Fin 6 → Bool), sixStep a s = s ↔ ∃ p : Fin 4, sixInput p = a ∧ sixHeld p = s := by
  decide

/-- 2. A knock runs them round in order, and mark 5 runs at half the input's rate. -/
theorem a_knock_runs_the_six_markers_held_states_round_and_mark_5_changes_every_second_knock :
    ∀ p : Fin 4, settle sixStep (sixInput (p + 1)) 3 (sixHeld p) = sixHeld (p + 1) ∧
      sixHeld (p + 2) 5 = !sixHeld p 5 := by
  decide

/-- 3. In any order: a run stays among the knock's states and, if it settles, settles at the next held state. -/
theorem every_run_of_a_six_marker_knock_in_any_order_that_settles_settles_at_the_next_held_state :
    ∀ (p : Fin 4) (s' : Fin 6 → Bool),
      Relation.ReflTransGen (TurnsSomeSix (sixInput (p + 1))) (sixHeld p) s' →
      s' ∈ sixKnockReach p ∧ (sixStep (sixInput (p + 1)) s' = s' → s' = sixHeld (p + 1)) := by
  have hclosed : ∀ (p : Fin 4), ∀ x ∈ sixKnockReach p, ∀ y : Fin 6 → Bool,
      TurnsSomeSix (sixInput (p + 1)) x y → y ∈ sixKnockReach p := by
    unfold TurnsSomeSix
    intro p
    fin_cases p <;> decide +kernel
  have hstart : ∀ p : Fin 4, sixHeld p ∈ sixKnockReach p := by decide
  have hend : ∀ (p : Fin 4), ∀ x ∈ sixKnockReach p,
      sixStep (sixInput (p + 1)) x = x → x = sixHeld (p + 1) := by decide
  intro p s' h
  have hin : s' ∈ sixKnockReach p := by
    induction h with
    | refl => exact hstart p
    | tail _ hyz ih => exact hclosed p _ ih _ hyz
  exact ⟨hin, hend p s' hin⟩

/-- 4. No two marks tell the four held states apart. -/
theorem no_two_marks_tell_the_six_markers_four_held_states_apart :
    ∀ i j : Fin 6, ∃ p q : Fin 4, p ≠ q ∧ sixHeld p i = sixHeld q i ∧ sixHeld p j = sixHeld q j := by
  decide

/-- 5. Said of held states: for every two marks, two different held states agree on both. -/
theorem for_every_two_marks_two_different_held_states_of_the_six_marker_agree_on_both :
    ∀ i j : Fin 6, ∃ (a a' : Bool) (s s' : Fin 6 → Bool),
      sixStep a s = s ∧ sixStep a' s' = s' ∧ s ≠ s' ∧ s i = s' i ∧ s j = s' j := by
  intro i j
  obtain ⟨p, q, hpq, hi, hj⟩ := no_two_marks_tell_the_six_markers_four_held_states_apart i j
  have hne : ∀ p q : Fin 4, p ≠ q → sixHeld p ≠ sixHeld q := by decide
  exact ⟨sixInput p, sixInput q, sixHeld p, sixHeld q,
    (the_six_markers_held_states_are_four_two_at_each_input _ _).2 ⟨p, rfl, rfl⟩,
    (the_six_markers_held_states_are_four_two_at_each_input _ _).2 ⟨q, rfl, rfl⟩,
    hne p q hpq, hi, hj⟩

/-- 6. Three marks do: marks 0, 1 and 2 fix the held state and its input. -/
theorem marks_0_1_and_2_tell_the_six_markers_held_states_apart :
    ∀ (a a' : Bool) (s s' : Fin 6 → Bool), sixStep a s = s → sixStep a' s' = s' →
      s 0 = s' 0 → s 1 = s' 1 → s 2 = s' 2 → a = a' ∧ s = s' := by
  intro a a' s s' h h'
  obtain ⟨p, rfl, rfl⟩ := (the_six_markers_held_states_are_four_two_at_each_input a s).1 h
  obtain ⟨q, rfl, rfl⟩ := (the_six_markers_held_states_are_four_two_at_each_input a' s').1 h'
  clear h h'
  revert p q
  decide

/-- 7. In a knock two marks can be unsettled at once. -/
theorem in_a_knock_of_the_six_marker_two_marks_can_be_unsettled_at_once :
    ∃ (p : Fin 4) (k : Nat) (i j : Fin 6), i ≠ j ∧
      sixStep (sixInput (p + 1)) (settle sixStep (sixInput (p + 1)) k (sixHeld p)) i ≠
        settle sixStep (sixInput (p + 1)) k (sixHeld p) i ∧
      sixStep (sixInput (p + 1)) (settle sixStep (sixInput (p + 1)) k (sixHeld p)) j ≠
        settle sixStep (sixInput (p + 1)) k (sixHeld p) j :=
  ⟨0, 1, 0, 3, by decide⟩

end APFSib.TwoModulators
