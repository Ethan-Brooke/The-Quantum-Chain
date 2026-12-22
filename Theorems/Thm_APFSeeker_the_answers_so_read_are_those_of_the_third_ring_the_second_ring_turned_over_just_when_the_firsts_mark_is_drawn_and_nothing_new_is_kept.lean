/-
name: APFSeeker_the_answers_so_read_are_those_of_the_third_ring_the_second_ring_turned_over_just_when_the_firsts_mark_is_drawn_and_nothing_new_is_kept
title: The answers so read are those of the third ring, the second ring turned over just when the first's mark is drawn, and nothing new is kept
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (355), Closet branch seeker/355-two-place-receiver-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The answer read on the two rings is the answer of the three-place result, for every expression.
 2. At a held cut the third ring of that result is the second ring, knocked twice just when the first ring's mark is drawn.
 3. For any finite list of questions there is one paid history that asks them all and gets the right answers, and it ends where it
    began.
note: The right answers are named in the proof; no device that finds them is given. This is a reading on demand. A result that lasts after the two rings change, or that is added to at each round, needs a place of its own, and that stays open. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheAnswerOfTheThreePlaceResultToAQuestion
import Theorems.Thm_APFSeeker_any_finite_list_of_such_questions_runs_on_the_original_served_trial_exactly_when_every_answer_matches_and_the_whole_costs_the_three_original_keys
import Definitions.Def_APFSeeker_AListOfQuestionsAskedOneAfterAnother

set_option autoImplicit false

namespace Seeker.Query355

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (drawCell readsCell)

open APFPaper5.K1.SideAndRing (knock)

open Seeker.Domain089 (context89)

open Seeker.Dispatch (Room)

open Third354 (three finish third)

theorem agrees (s : Room) (e : Expr) : value (result s.2 e) = reply s e := by
  have h := fromAny (pad s.2) e
  rw [padded] at h
  exact congrArg value h

theorem heldTarget {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : Self232.paid C hr x w s) :
    readsCell (third (finish (pad s.2))) =
      if (context89 s.2 0).2 3 then knock (knock (context89 s.2 1)) else context89 s.2 1 := by
  have h := Third354.placed (pad s.2) (by rw [padded]; exact p.2.2.1.2.2 1)
  have ans := h.2.2.2.2
  rw [padded] at ans
  exact ans

/-- From any such paid cut there is a successful finite interrogation for
any fixed list, including the entire third interior. No new record is kept. -/
theorem answers {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : Self232.paid C hr x w s) (es : List Expr) :
    Persistence307.paid C hr x
      (w.append (tests (s.2.1 0) (es.map fun e => (e,reply s e)))) s := by
  have h : matchesAll s (es.map fun e => (e,reply s e)) := by
    intro q hq
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact agrees s e
  exact (forLists p _).2 h

end Seeker.Query355
