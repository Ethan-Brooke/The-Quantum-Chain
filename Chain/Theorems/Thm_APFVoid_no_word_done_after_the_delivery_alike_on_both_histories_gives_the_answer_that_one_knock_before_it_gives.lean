/-
name: APFVoid_no_word_done_after_the_delivery_alike_on_both_histories_gives_the_answer_that_one_knock_before_it_gives
title: No word done after the delivery, alike on both histories, gives the answer that one knock before it gives
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 noDelayedRead: with the two members set alike, let one word be done after the keeper on both histories, whatever word it is. It is not allowed in just the
 cases in which the question after an earlier knock of the first member is answered yes.
note: What the keeper loses is not got back later. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFVoid_from_both_original_launches_the_kept_sums_are_alike_for_every_later_run_and_one_earlier_knock_of_the_first_member_sets_them_apart_at_three_eps
import Theorems.Thm_APFVoid_the_two_ways_round_the_triangle_of_352_differ_by_twice_the_skew_rest_and_with_the_knocked_rest_they_decide_the_shared_turn
import Definitions.Def_APFVoid_TheQuestionOfTheKeptTopLeftEntry
import Definitions.Def_APFVoid_ThreeContactsTakenOneWayRoundATriangle

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Meet317 Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Astra.SumKeeper316

-- Allow the proposed substitute to use any common terminal word whatever.
-- Before delivery the original first-member knock changes which residual survives.

theorem noDelayedRead {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (book : booked s)
    (l : signAt s 0=(true,true)) (r : signAt s 1=(true,true)) :
    ¬ ∃ (k : Ctx) (u : Word Fr gTwo k), ∀ o,
      (InClass C gTwo x ⟨k,(history w o).append u⟩ ↔
        InClass C gTwo x ⟨gTwo,(history (w.append (nativeWord 0)) o).append (askCarry true)⟩) := by
  rintro ⟨k,u,h⟩
  obtain ⟨same,readout⟩ := stepTest p book l r
  have a := (readout false).1 true
  have b := (readout true).1 true
  exact Bool.noConfusion (a.mp ((h false).mp ((same u).mpr ((h true).mpr (b.mpr rfl)))))

end Astra.ExchangeCancel316
