/-
name: APFSeeker_On_a_reached_history_a_crossing_is_safe_exactly_when_it_wakes_the_ring_and_two_fixed_mirror_orders_of_seven_refreshes_end_with_the_same_third_mark
title: On a reached history a crossing is safe exactly when it wakes the ring and two fixed mirror orders of seven refreshes end with the same third mark
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. checks_on_reached, test_iff: one start and two orders.
 2. exact_test, ordinary: the histories made by the test are the same, and settle to their count of knocks.
note: That a crossing must pass the test is a premise. A Seeker side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach
import Theorems.Thm_APFSeeker_One_fixed_list_blanks_a_ring_crossed_back_after_one_change_from_every_settled_start_and_from_the_blank_ring_two_lists_of_three_lead_to_two_settled_ends
import Definitions.Def_APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing

set_option autoImplicit false

namespace Blank362

open LawsOfForm CausalOrder OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.E4AsWritten (TurnsSome)

theorem checks_on_reached {x z : St} (h : Follow true x z) : Verified x := by
  cases h with
  | rest a =>
    rcases OwnMotion.four _ a with rfl|rfl|rfl|rfl <;> decide
  | @normal u k a hk =>
    rcases OwnMotion.four _ a with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide
  | pendingStep b i e t =>
    rcases e with rfl|rfl|rfl|rfl
    · exact absurd rfl (t rfl)
    all_goals cases b <;> decide

theorem test_iff {x z : St} (h : Follow true x z) :
    let y := CompletionStudy.flip x
    Settles y ↔ ¬held y ∧ read3 false y = read3 true y :=
  (signal_after_move h).1.symm.trans (checks_on_reached h).2

theorem exact_test {u x : St} {n : ℕ} {p : Bool} :
    Checked u n p x ↔ History u n p x := by
  constructor
  · intro a
    induction a with
    | start h => exact History.start h
    | gate _ m ih => exact History.gate ih m
    | cross _ d e ih => exact History.cross ih ((test_iff (forecast ih)).mpr ⟨d,e⟩)
  · intro a
    induction a with
    | start h => exact Checked.start h
    | gate _ m ih => exact Checked.gate ih m
    | cross r s ih => exact Checked.cross ih s.1 (((test_iff (forecast r)).mp s).2)

theorem ordinary {u x : St} {n : ℕ} {p : Bool} (h : Checked u n p x) :
    (held x ∨ Settles x) ∧ (∃ v, EndsAt x v) ∧
    ∀ v, EndsAt x v → (x.1,v) = knock^[n] u :=
  arbitrary_crossings (exact_test.mp h)

end Blank362
