/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_the_exchange_is_its_own_undoing_moves_with_both_moves_takes_each_rest_two_on_as_two_knocks_and_merges_no_futures_while_the_redraw_merges_150_and_148
title: On K1's ring the exchange is its own undoing, moves with both moves, takes each rest two on as two knocks do,
 and merges no futures, while the redraw agrees with it at every rest and merges 150 and 148
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 14:55 (see the definitions file). The Seeker's 303 on the original receiver,
 here on K1's side and ring with its two moves (the E4 ring of 18 and 19 December); record 104 (a held ring "the same
 with a sign turned" is the same wiring with its marks renamed); record 115 (Auditor 222: no merger of held
 distinctions by a record-free process).
status: theorems on supplied definitions; the finite checks are kernel decisions.
statement: in words.
 1. (the_exchange_undoes_itself) The exchange done twice is no change; so it is one to one.
 2. (the_exchange_moves_with_both_moves) It commutes with turning the side over and with an update, so with every
    word of moves and with the knock: a symmetry of the ring, record 104's renaming.
 3. (an_update_keeps_each_rest, the_exchange_takes_each_rest_two_on, a_knock_takes_each_rest_one_on,
    at_a_rest_the_exchange_is_two_knocks) At a rest an update changes nothing, a knock goes one rest on and the
    exchange two: both signs cross, the two-knock action the Seeker's 303 names.
 4. (the_exchange_crosses_both_output_signs_at_each_rest)
 5. (the_exchange_keeps_the_reached_states) What is reached from the rests stays reached.
 6. (the_exchange_merges_no_futures) Read at all eight marks, two states have one future after the exchange exactly
    when they had one before.
 7. (the_redraw_agrees_with_the_exchange_at_every_rest)
 8. (the_redraw_merges_150_and_148) 150 and 148 are both reached; read at all eight marks they have two futures (mark 1
    tells them apart at once); the redraw takes both to the first rest, 73. The exchange takes them to 105 and 73,
    still apart.
note: What it shows: on K1's ring, the Seeker's 303 contrast holds with the ring's own two moves. The exchange and
 the redraw act alike on every settled ring; only the exchange has an undoing on the full domain, and the redraw is
 the kind of record-free merger record 115 flags (Auditor 222). What it does not show: anything about the original
 B06 service, keys or bills; which of the two a held occupant does. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_ALightClockTheFrontAlongAnAxisTheReplyTheExchangeAndTheRedrawOnK1sRingAndTheClocksRun
import Theorems.Thm_APFSib_on_K1s_ring_118_states_are_reached_from_the_rests_and_read_at_marks_3_and_7_they_have_47_causal_states_at_mark_3_43_and_at_all_eight_marks_118
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.LightClock

open LawsOfForm APFSib.Predictor APFSib.E4Ring

theorem pairSwap_pairSwap (k : Fin 8) : pairSwap (pairSwap k) = k := by
  fin_cases k <;> rfl

/-- 1. The exchange done twice is no change. -/
theorem the_exchange_undoes_itself (s : E4Ring.St) : exchange (exchange s) = s := by
  obtain ⟨a, f⟩ := s
  simp only [exchange, pairSwap_pairSwap]

/-- 1. So it is one to one. -/
theorem the_exchange_is_one_to_one : Function.Injective exchange := by
  intro x y h
  rw [← the_exchange_undoes_itself x, ← the_exchange_undoes_itself y, h]

/-- 2. The exchange commutes with both moves. -/
theorem the_exchange_moves_with_both_moves (m : Bool) (s : E4Ring.St) : exchange (move m s) = move m (exchange s) := by
  obtain ⟨a, f⟩ := s
  cases m
  · rfl
  · simp only [move, exchange, Prod.mk.injEq, true_and]
    funext k
    fin_cases k <;> simp [eightStep, pairSwap, nor2, Bool.or_comm]

/-- 2. So with every word of moves. -/
theorem the_exchange_moves_with_every_word (w : List Bool) (s : E4Ring.St) :
    exchange (run move w s) = run move w (exchange s) := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih => simp only [run]; rw [ih, the_exchange_moves_with_both_moves]

/-- 2. And with the knock. -/
theorem the_exchange_moves_with_the_knock (s : E4Ring.St) : exchange (knock s) = knock (exchange s) :=
  the_exchange_moves_with_every_word _ s

/-- 3. At a rest an update changes nothing. -/
theorem an_update_keeps_each_rest (j : Fin 4) : move true (rest j) = rest j := by
  revert j; decide +kernel

/-- 3. The exchange takes each rest two on. -/
theorem the_exchange_takes_each_rest_two_on (j : Fin 4) : exchange (rest j) = rest (j + 2) := by
  revert j; decide +kernel

/-- 3. A knock takes each rest one on. -/
theorem a_knock_takes_each_rest_one_on (j : Fin 4) : knock (rest j) = rest (j + 1) := by
  revert j; decide +kernel

/-- 3. At a rest the exchange is two knocks. -/
theorem at_a_rest_the_exchange_is_two_knocks (j : Fin 4) : exchange (rest j) = knock (knock (rest j)) := by
  rw [the_exchange_takes_each_rest_two_on, a_knock_takes_each_rest_one_on, a_knock_takes_each_rest_one_on, add_assoc]
  rfl

/-- 4. The exchange crosses both output signs at each rest. -/
theorem the_exchange_crosses_both_output_signs_at_each_rest (j : Fin 4) :
    (exchange (rest j)).2 3 = !(rest j).2 3 ∧ (exchange (rest j)).2 7 = !(rest j).2 7 := by
  revert j; decide +kernel

/-- 5. The exchange keeps the reached states. -/
theorem the_exchange_keeps_the_reached_states (s : E4Ring.St) (h : Reached s) : Reached (exchange s) := by
  induction h with
  | fromRest j => rw [the_exchange_takes_each_rest_two_on]; exact Reached.fromRest _
  | byMove m _ ih => rw [the_exchange_moves_with_both_moves]; exact Reached.byMove m ih

/-- 6. Read at all eight marks, the exchange merges no futures and parts none. -/
theorem the_exchange_merges_no_futures (x y : E4Ring.St) :
    SameFuture move rawMarksAll (exchange x) (exchange y) ↔ SameFuture move rawMarksAll x y := by
  have key : ∀ z : E4Ring.St, rawMarksAll (exchange z) = fun k => rawMarksAll z (pairSwap k) := fun _ => rfl
  constructor
  · intro h w
    have := h w
    rw [← the_exchange_moves_with_every_word, ← the_exchange_moves_with_every_word, key, key] at this
    funext k
    have := congrFun this (pairSwap k)
    simpa [pairSwap_pairSwap] using this
  · intro h w
    rw [← the_exchange_moves_with_every_word, ← the_exchange_moves_with_every_word, key, key, h w]

/-- 7. The redraw agrees with the exchange at every rest. -/
theorem the_redraw_agrees_with_the_exchange_at_every_rest (j : Fin 4) : redraw (rest j) = exchange (rest j) := by
  revert j; decide +kernel

/-- 8. 150 and 148 are reached and have two futures at all eight marks; the redraw takes both to 73; the exchange
keeps them apart. -/
theorem the_redraw_merges_150_and_148 :
    Reached (ofCode 150) ∧ Reached (ofCode 148) ∧
      ¬ SameFuture move rawMarksAll (ofCode 150) (ofCode 148) ∧
      redraw (ofCode 150) = rest 0 ∧ redraw (ofCode 148) = rest 0 ∧ code (rest 0) = 73 ∧
      exchange (ofCode 150) = ofCode 105 ∧ exchange (ofCode 148) = rest 0 := by
  refine ⟨(a_listed_code_is_reached 150 (by decide +kernel)).1, (a_listed_code_is_reached 148 (by decide +kernel)).1,
    ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro h
  have := congrFun (h []) 1
  revert this
  decide +kernel

end APFSib.LightClock
