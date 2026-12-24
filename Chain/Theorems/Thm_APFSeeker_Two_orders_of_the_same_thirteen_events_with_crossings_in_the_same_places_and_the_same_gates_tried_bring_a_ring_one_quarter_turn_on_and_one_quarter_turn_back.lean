/-
name: APFSeeker_Two_orders_of_the_same_thirteen_events_with_crossings_in_the_same_places_and_the_same_gates_tried_bring_a_ring_one_quarter_turn_on_and_one_quarter_turn_back
title: Two orders of the same thirteen events, with crossings in the same places and the same gates tried, bring a ring one quarter turn on and one quarter turn back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. timing: the same list of events in another order, and each choice of gates is its own mirror.
 2. checked: from every settled start each event changes something, the ring is first settled at the end, and as many gate changes are made in both.
 3. action: the two ends undo each other.
note: A Seeker side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoOrdersOfThirteenEventsOnARingAndWhatIsCountedAlongThem
import Theorems.Thm_APFSeeker_For_a_ring_with_a_history_of_safe_crossings_and_a_waiting_input_gate_one_question_after_two_orders_tells_whether_two_opposite_starts_stay_apart_for_all_delays
import Definitions.Def_APFSeeker_OneCrossingAndOneRound

set_option autoImplicit false

namespace Order363

open LawsOfForm OwnMotion PhaseRetention

open APFPaper5.K1.SideAndRing (St held knock)

theorem timing :
    (order false).Perm (order true) ∧
    ∀ b, (order b).map (fun i => i == 0) =
      [true,false,false,true,false,false,false,true,false,false,false,false,false] ∧
    ∀ k ∈ order b, swapG (selectG k) = selectG k := by
  decide

theorem checked (z : St) (h : held z) (b : Bool) :
    valid z (order b) = true ∧
    work z (order b) = (if z.1 then 14 else 16) ∧
    run (order b) z = advance b z := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem action (z : St) (h : held z) (b : Bool) :
    held (advance b z) ∧ (advance b z).1 = !z.1 ∧
    advance (!b) (advance b z) = z ∧ advance b (advance b z) = twin z ∧
    advance b (knock z) = knock (advance b z) ∧
    (advance b z).2 3 ≠ (advance (!b) z).2 3 := by
  rcases OwnMotion.four z h with rfl|rfl|rfl|rfl <;> cases b <;> decide

end Order363
