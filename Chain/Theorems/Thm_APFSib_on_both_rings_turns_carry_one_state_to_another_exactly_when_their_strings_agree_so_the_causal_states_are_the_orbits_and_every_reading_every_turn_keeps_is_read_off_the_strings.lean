/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_both_rings_turns_carry_one_state_to_another_exactly_when_their_strings_agree_so_the_causal_states_are_the_orbits_and_every_reading_every_turn_keeps_is_read_off_the_strings
title: On both rings, turns carry one state to another exactly when their strings agree; so the causal states are the
 orbits, and every reading every turn keeps is read off the strings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 08:06 ("keep going until it's done"). The packet of 2026-12-18 left open that
 the causal states are the orbits of the turns, and supplied the strings as the reading. Prior work of the same shape
 on file: the quarter-turn one world's "two ways of linking are one turn apart exactly when their loop counts agree"
 (links on the grid, no members); the book of records' "a state is reached by local steps exactly when the joint
 records agree"; the 27 November ring (no record every turn keeps gives a member a side).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words.
 The machine in general.
 1. (a_run_of_two_words_is_the_run_of_the_one_then_the_other) Running a word and then another is running the two
    words joined.
 The 27 November ring.
 2. (a_turn_is_a_turn_by_its_member) A turn at a member is the turn by the choice of that member alone.
 3. (two_turns_by_are_one_turn_by_their_sum) A turn by one choice and then by another is the turn by their sum,
    counted in twos.
 4. (the_word_for_a_choice_turns_by_that_choice) The word for a choice turns by it.
 5. (on_the_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree)
 6. (on_the_ring_two_states_have_one_future_exactly_when_turns_carry_one_to_the_other) So the causal states, read at
    the strings, are the orbits of the turns.
 7. (on_the_ring_every_reading_every_turn_keeps_is_read_off_the_strings) Any reading whatever, of any kind, that
    every turn keeps is a function of the strings.
 8. (on_the_ring_where_the_strings_agree_every_reading_every_turn_keeps_has_one_future) So no reading every turn
    keeps tells apart, now or after any word, two states whose strings agree. The strings are the finest reading the
    turns keep: they are kept (packet of 2026-12-18), and every kept reading is read off them.
 The ring of quarter turns.
 9. (a_quarter_turn_is_a_turn_by_one_at_its_member)
 10. (two_turns_by_are_one_turn_by_their_sum) counted in fours.
 11. (a_run_of_quarter_turns_at_one_member_is_a_turn_by_their_number_there)
 12. (the_word_for_counts_turns_by_those_counts)
 13. to 16. As 5 to 8, on the ring of quarter turns.
 The chain's rule for links.
 17. (the_chains_turn_of_links_is_its_rule_along_each_axis) On the grid, the chain's turn of the links along an
    axis is the rule along the step to the next place on that axis.
 18. (on_the_quarter_turn_ring_a_turn_moves_the_links_by_the_chains_rule_along_the_ring) On the ring of quarter
    turns, a turn by counts moves the links by the same rule along the step from member k to member k + 1.
note: What it shows. Item 1 of the packet (causal states are the orbits) is closed on both rings. Item 2 (the strings
 were supplied as the reading) is closed in this sense: whatever reading every turn keeps, the predictor of that
 reading sees no more than the strings (8 and 16). "Every turn keeps the reading" is the hypothesis; read as "a turn
 keeps no record of having been taken", it is P2's kind of statement, but that reading is this seat's and is not
 typed here. The link rule is the chain's (17, 18); a member of the ring of quarter turns is a bare count of quarter
 turns, which matches the chain's number at a place only where that number is a unit times a fixed one (as the held
 number (1 + i) times a power of i, row 1541). The member as a count is not derived here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATurnByAChoiceAtEachMemberOfEitherRingAWordThatMakesItAndTheChainsRuleForLinksAlongAStep
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Theorems.Thm_APFSib_the_minimal_predictor_is_unique_and_on_a_ring_with_local_turns_its_causal_states_are_the_strings_with_every_member_raw
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.Predictor

variable {S A O : Type}

/-- 1. Running a word and then another is running the two joined. -/
theorem a_run_of_two_words_is_the_run_of_the_one_then_the_other (step : A → S → S) (u v : List A) (x : S) :
    run step (u ++ v) x = run step v (run step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (step a x)

end APFSib.Predictor

namespace APFSib.OddEvenRing

open APFSib.Predictor APFB06.ByTheTie.Ring

/-- 2. A turn at a member is the turn by the choice of that member alone. -/
theorem a_turn_is_a_turn_by_its_member (i : Fin 3) (x : GS) :
    localTurn i x = turnBy (fun j => decide (j = i)) x := by
  ext j
  · simp only [localTurn, turnBy]; by_cases h : j = i <;> simp [h]
  · simp only [localTurn, turnBy]; fin_cases i <;> fin_cases j <;> simp

/-- 3. A turn by one choice, then by another, is the turn by their sum counted in twos. -/
theorem two_turns_by_are_one_turn_by_their_sum (D D' : Fin 3 → Bool) (x : GS) :
    turnBy D' (turnBy D x) = turnBy (fun j => xor (D j) (D' j)) x := by
  ext j <;> simp only [turnBy] <;> cases x.1 j <;> cases D j <;> cases D' j <;> simp

theorem a_turn_by_nothing_is_nothing (x : GS) : turnBy (fun _ => false) x = x := by
  ext j <;> simp [turnBy]

theorem a_word_of_at_most_one_turn_turns_by_it (j : Fin 3) (b : Bool) (x : GS) :
    run localTurn (if b then [j] else []) x = turnBy (fun m => decide (m = j) && b) x := by
  cases b
  · simp [run, a_turn_by_nothing_is_nothing]
  · simp [run, a_turn_is_a_turn_by_its_member]

/-- 4. The word for a choice turns by it. -/
theorem the_word_for_a_choice_turns_by_that_choice (D : Fin 3 → Bool) (x : GS) :
    run localTurn (wordFor D) x = turnBy D x := by
  simp only [wordFor, a_run_of_two_words_is_the_run_of_the_one_then_the_other,
    a_word_of_at_most_one_turn_turns_by_it, two_turns_by_are_one_turn_by_their_sum]
  congr 1
  funext m
  fin_cases m <;> simp

/-- 5. On the ring, turns carry one state to another exactly when their strings agree. -/
theorem on_the_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree (x y : GS) :
    ringStrings x = ringStrings y ↔ ∃ w : List (Fin 3), run localTurn w x = y := by
  constructor
  · intro h
    refine ⟨wordFor (fun j => xor (x.1 j) (y.1 j)), ?_⟩
    rw [the_word_for_a_choice_turns_by_that_choice]
    ext j
    · simp [turnBy]
    · have hk := congrFun h j
      simp only [ringStrings, string] at hk
      simp only [turnBy]
      revert hk
      cases x.1 j <;> cases y.1 j <;> cases x.1 (j + 1) <;> cases y.1 (j + 1) <;> cases x.2 j <;>
        cases y.2 j <;> simp
  · rintro ⟨w, rfl⟩
    exact (a_run_keeps_a_reading_every_step_keeps localTurn ringStrings
      on_the_ring_every_turn_keeps_the_strings w x).symm

/-- 6. So, read at the strings, the causal states are the orbits of the turns. -/
theorem on_the_ring_two_states_have_one_future_exactly_when_turns_carry_one_to_the_other (x y : GS) :
    SameFuture localTurn ringStrings x y ↔ ∃ w : List (Fin 3), run localTurn w x = y :=
  (on_the_ring_one_future_is_one_set_of_strings x y).trans
    (on_the_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree x y)

/-- 7. Any reading every turn keeps is read off the strings. -/
theorem on_the_ring_every_reading_every_turn_keeps_is_read_off_the_strings (O : Type) (R : GS → O)
    (hR : ∀ i x, R (localTurn i x) = R x) : ∃ F : (Fin 3 → Bool) → O, ∀ x, R x = F (ringStrings x) := by
  refine ⟨fun t => R (fun _ => false, t), fun x => ?_⟩
  obtain ⟨w, hw⟩ := (on_the_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree x
    (fun _ => false, ringStrings x)).1 (by funext k; simp [ringStrings, string])
  show R x = R (fun _ => false, ringStrings x)
  rw [← hw, a_run_keeps_a_reading_every_step_keeps localTurn R hR]

/-- 8. Where the strings agree, every reading every turn keeps has one future. -/
theorem on_the_ring_where_the_strings_agree_every_reading_every_turn_keeps_has_one_future (O : Type)
    (R : GS → O) (hR : ∀ i x, R (localTurn i x) = R x) (x y : GS) (h : ringStrings x = ringStrings y) :
    SameFuture localTurn R x y := by
  obtain ⟨F, hF⟩ := on_the_ring_every_reading_every_turn_keeps_is_read_off_the_strings O R hR
  exact (where_every_step_keeps_the_reading_one_future_is_one_reading localTurn R hR x y).2
    (by rw [hF, hF, h])

end APFSib.OddEvenRing

namespace APFSib.QuarterTurnRing

open APFSib.Predictor

/-- 9. A quarter turn at a member is the turn by one count there and none elsewhere. -/
theorem a_quarter_turn_is_a_turn_by_one_at_its_member (i : Fin 3) (x : QS) :
    quarterTurn i x = qturnBy (fun j => if j = i then 1 else 0) x := by
  ext j
  · simp only [quarterTurn, qturnBy]; split_ifs <;> simp
  · rfl

/-- 10. A turn by counts, then by others, is the turn by their sum counted in fours. -/
theorem two_turns_by_are_one_turn_by_their_sum (g g' : Fin 3 → ZMod 4) (x : QS) :
    qturnBy g' (qturnBy g x) = qturnBy (g + g') x := by
  ext j <;> simp only [qturnBy, Pi.add_apply] <;> ring

/-- 11. A run of quarter turns at one member is the turn by their number there. -/
theorem a_run_of_quarter_turns_at_one_member_is_a_turn_by_their_number_there (i : Fin 3) (n : ℕ) (x : QS) :
    run quarterTurn (List.replicate n i) x = qturnBy (fun j => if j = i then (n : ZMod 4) else 0) x := by
  induction n generalizing x with
  | zero => ext j <;> simp [run, qturnBy]
  | succ n ih =>
    rw [List.replicate_succ]
    show run quarterTurn (List.replicate n i) (quarterTurn i x) = _
    rw [ih, a_quarter_turn_is_a_turn_by_one_at_its_member, two_turns_by_are_one_turn_by_their_sum]
    congr 1; funext j; simp only [Pi.add_apply]; split_ifs <;> push_cast <;> ring

/-- 12. The word for counts turns by them. -/
theorem the_word_for_counts_turns_by_those_counts (g : Fin 3 → ZMod 4) (x : QS) :
    run quarterTurn (qwordFor g) x = qturnBy g x := by
  simp only [qwordFor, a_run_of_two_words_is_the_run_of_the_one_then_the_other,
    a_run_of_quarter_turns_at_one_member_is_a_turn_by_their_number_there, two_turns_by_are_one_turn_by_their_sum]
  congr 1; funext m; fin_cases m <;> simp

/-- 13. On the ring of quarter turns, turns carry one state to another exactly when their strings agree. -/
theorem on_the_quarter_turn_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree (x y : QS) :
    qstrings x = qstrings y ↔ ∃ w : List (Fin 3), run quarterTurn w x = y := by
  constructor
  · intro h
    refine ⟨qwordFor (fun j => y.1 j - x.1 j), ?_⟩
    rw [the_word_for_counts_turns_by_those_counts]
    ext j
    · simp only [qturnBy]; ring
    · have hk := congrFun h j
      simp only [qstrings, qstring] at hk
      simp only [qturnBy]
      linear_combination hk
  · rintro ⟨w, rfl⟩
    exact (a_run_keeps_a_reading_every_step_keeps quarterTurn qstrings a_quarter_turn_keeps_the_strings w x).symm

/-- 14. So, read at the strings, the causal states are the orbits of the quarter turns. -/
theorem on_the_quarter_turn_ring_two_states_have_one_future_exactly_when_turns_carry_one_to_the_other (x y : QS) :
    SameFuture quarterTurn qstrings x y ↔ ∃ w : List (Fin 3), run quarterTurn w x = y :=
  (on_the_quarter_turn_ring_one_future_is_one_set_of_strings x y).trans
    (on_the_quarter_turn_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree x y)

/-- 15. Any reading every quarter turn keeps is read off the strings. -/
theorem on_the_quarter_turn_ring_every_reading_every_turn_keeps_is_read_off_the_strings (O : Type) (R : QS → O)
    (hR : ∀ i x, R (quarterTurn i x) = R x) : ∃ F : (Fin 3 → ZMod 4) → O, ∀ x, R x = F (qstrings x) := by
  refine ⟨fun t => R (fun _ => 0, t), fun x => ?_⟩
  obtain ⟨w, hw⟩ := (on_the_quarter_turn_ring_turns_carry_one_state_to_another_exactly_when_their_strings_agree x
    (fun _ => 0, qstrings x)).1 (by funext k; simp [qstrings, qstring])
  show R x = R (fun _ => 0, qstrings x)
  rw [← hw, a_run_keeps_a_reading_every_step_keeps quarterTurn R hR]

/-- 16. Where the strings agree, every reading every quarter turn keeps has one future. -/
theorem on_the_quarter_turn_ring_where_the_strings_agree_every_reading_every_turn_keeps_has_one_future
    (O : Type) (R : QS → O) (hR : ∀ i x, R (quarterTurn i x) = R x) (x y : QS) (h : qstrings x = qstrings y) :
    SameFuture quarterTurn R x y := by
  obtain ⟨F, hF⟩ := on_the_quarter_turn_ring_every_reading_every_turn_keeps_is_read_off_the_strings O R hR
  exact (where_every_step_keeps_the_reading_one_future_is_one_reading quarterTurn R hR x y).2
    (by rw [hF, hF, h])

end APFSib.QuarterTurnRing

namespace APFSib.ChainRule

open APFPaper6.TurnRule3

/-- 17. On the grid, the chain's turn of the links along an axis is the rule along the step to the next place on
that axis. -/
theorem the_chains_turn_of_links_is_its_rule_along_each_axis (k : Fin 3) (g lnk : V3 → ZMod 4) :
    APFSib.Links.turnLinks k g lnk = turnLinksAlong (APFPaper6.MarkGrid.ahead k) g lnk :=
  rfl

/-- 18. On the ring of quarter turns, a turn by counts moves the links by the same rule along the step from member
`k` to member `k + 1`. -/
theorem on_the_quarter_turn_ring_a_turn_moves_the_links_by_the_chains_rule_along_the_ring (g : Fin 3 → ZMod 4)
    (x : APFSib.QuarterTurnRing.QS) :
    (APFSib.QuarterTurnRing.qturnBy g x).2 = turnLinksAlong (fun k : Fin 3 => k + 1) g x.2 :=
  rfl

end APFSib.ChainRule
