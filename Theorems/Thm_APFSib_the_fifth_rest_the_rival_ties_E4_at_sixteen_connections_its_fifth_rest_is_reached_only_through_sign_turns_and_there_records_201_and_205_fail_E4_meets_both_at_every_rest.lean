/-
APF Foundation Ledger — theorem node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_the_fifth_rest_the_rival_ties_E4_at_sixteen_connections_its_fifth_rest_is_reached_only_through_sign_turns_and_there_records_201_and_205_fail_E4_meets_both_at_every_rest
title: The fifth rest: the rival ties E4 at sixteen connections; its fifth rest is reached only through sign turns,
 and there records 201 and 205 fail; E4 meets both at every rest
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 176 to Sib and the builder (14 December), on records 214 and 215: "Please check whether the actual
 admitted intervention puts it in the domain of 201 and 205." Seeker 195, section 4, for the rival and the word
 11200020. Used: this packet's definitions; the eight-marks packet's networks (row 1527), e4_meets_all (row 1531),
 run_add and run_fixed (row 1530), and e4_has_exactly_four_held_states (row 1566). Basis line: built against
 master 0945ba8, BASIS 58; bears on records 201, 205, 214 and 215 (the receiver's wiring, S5); no counted end
 imports it.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words.
 1. (rival_crosses_over_two_things_and_ties_E4_at_sixteen) Every mark of the rival crosses over two things; the
    rival and E4 have sixteen connections each; they differ only at marks 6 and 7.
 2. (rival_meets_A_B_Q_and_S, rival_fails_C) At E4's four held states the rival meets A (it halves, each knock
    arriving by the fourth step), B and Q at marks 3 and 7, and S with the same renaming; it fails C (on the knock
    from 73, its second step turns two marks).
 3. (the_fifth_rest) At input unmarked the rival keeps a fifth state, marks 0 and 4 marked (mask 17). It is none of
    the four held states. S fixes it. E4 does not keep it.
 4. (sign_turns_reach_the_fifth_rest) The word 11200020 (two steps at input marked, the sign turn, three steps
    unmarked, the sign turn, a step unmarked) takes the held state 73 to it; the word 2020 takes the held state 148
    to it.
 5. (no_word_of_steps_alone_reaches_the_fifth_rest) No word of steps alone, at whatever inputs, takes any held
    state to it: forty-nine states hold all four held states, the rival's steps keep them, and the fifth rest is
    not among them.
 6. (the_knock_from_the_fifth_rest) From it the knock never comes to rest: the run at input marked goes 17, 0, 238,
    0, 238 and so on, and neither 0 nor 238 is kept at input marked. The ordinary knock's four steps turn every
    mark (17 to 238), so on no two marks is it a quarter turn: both turn.
 7. (the_rival_fails_every_reading) So the rival fails each reading of records 201 and 205 at every rest: not every
    rest is held; not every reached rest is held; from some rest the knock comes to no rest (for any reading
    marks); two knocks from some rest come to no rest (for any renaming).
 8. (E4_meets_every_reading) E4 meets each: every rest is one of its four held states (row 1566), so every reached
    rest is; from every rest the knock arrives at the next held state with exactly one of marks 3 and 7 turned; and
    S takes the state two knocks on back to the rest.
 9. (of_the_two_at_sixteen_E4_alone_meets_records_201_and_205_at_every_rest) Of the two drawings at sixteen
    connections, E4 meets records 201 and 205 read at every rest and the rival meets neither.
note: Not typed: Seeker 195's narrower search itself, which leaves exactly these two at sixteen connections and none
 cheaper (held vectors, alternating drive, S and arrival; his check195.py). It was rerun at this seat in Python
 (checks/replay_fifth_rest.py): 18, 207 and 1,003 drawings at 12, 14 and 16 meet the fixed points; arrival leaves
 the two; with every rest held, or every reached rest held, it leaves E4 alone; without arrival, two drawings at 14
 have no rest beyond the four. Not shown: that steps of one update, or the isolated sign turn, are admitted words of
 a replacement drawing (B06 admission); the commands are circuit commands. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRivalAtSixteenConnectionsItsFifthRestTheSignTurnAndRecords201And205ReadAtEveryRest
import Theorems.Thm_APFSib_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn_so_E4s_eight_are_the_least
import Theorems.Thm_APFSib_exactly_four_held_states_does_not_force_eight_six_marks_meet_A_B_Q_C_with_exactly_four_so_do_seven_crosses_over_two_things_sevenNet_has_five_E4_has_four
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFSib.FifthRest

open APFSib.EightMarks

/-- 1. The rival crosses over two things at every mark and ties E4 at sixteen connections. -/
theorem rival_crosses_over_two_things_and_ties_E4_at_sixteen :
    (∀ i, (rivalNet i).card = 2) ∧ connections rivalNet = 16 ∧ connections e4Net = 16 ∧
      (∀ i : Fin 8, i ≠ 6 → i ≠ 7 → rivalNet i = e4Net i) ∧ rivalNet 6 ≠ e4Net 6 ∧ rivalNet 7 ≠ e4Net 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 2. At E4's held states the rival meets A, B and Q at marks 3 and 7, and S. -/
theorem rival_meets_A_B_Q_and_S :
    Halves rivalNet e4HeldStates ∧ ReadByTwo e4HeldStates 3 7 ∧ QuarterTurns e4HeldStates 3 7 ∧
      HalfTurn rivalNet e4HeldStates := by
  refine ⟨⟨?_, ?_, 3, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro c
    fin_cases c <;> decide +kernel
  · intro c
    exact ⟨4, by fin_cases c <;> decide +kernel⟩
  · unfold QuarterTurns
    decide
  · refine ⟨halfTurnPerm, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro c i
      fin_cases c <;> fin_cases i <;> rfl

/-- 2. The rival fails C: on the knock from 73 its second step turns two marks. -/
theorem rival_fails_C : ¬ OneAtATime rivalNet e4HeldStates := by
  intro hC
  have h := hC 2 1
  revert h
  decide +kernel

/-- 3. The fifth rest: kept at input unmarked, none of the held states, fixed by S, not kept by E4. -/
theorem the_fifth_rest :
    step rivalNet false fifthRest = fifthRest ∧
      (∀ c : Fin 4, ¬ (false = inputAt c ∧ fifthRest = e4HeldStates c)) ∧
      (∀ i, fifthRest (halfTurnPerm i) = fifthRest i) ∧ step e4Net false fifthRest ≠ fifthRest := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro c
    fin_cases c <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

/-- 4. Sign turns reach it: 11200020 from 73, and 2020 from 148. -/
theorem sign_turns_reach_the_fifth_rest :
    cmdRun rivalNet [some true, some true, none, some false, some false, some false, none, some false]
        (e4HeldStates 2) = fifthRest ∧
      cmdRun rivalNet [none, some false, none, some false] (e4HeldStates 0) = fifthRest := by
  constructor <;> decide +kernel

/-- 5. No word of steps alone takes any held state to it. -/
theorem no_word_of_steps_alone_reaches_the_fifth_rest :
    ∀ (c : Fin 4) (as : List Bool), cmdRun rivalNet (as.map some) (e4HeldStates c) ≠ fifthRest := by
  have closed : ∀ n ∈ driveClosed, ∀ a : Bool, ∃ m ∈ driveClosed, step rivalNet a (ofMask n) = ofMask m := by
    decide +kernel
  have heldIn : ∀ c : Fin 4, ∃ n ∈ driveClosed, e4HeldStates c = ofMask n := by
    decide +kernel
  have notIn : ∀ n ∈ driveClosed, ofMask n ≠ fifthRest := by
    decide +kernel
  have keep : ∀ (as : List Bool) (z : Fin 8 → Bool), (∃ n ∈ driveClosed, z = ofMask n) →
      ∃ n ∈ driveClosed, cmdRun rivalNet (as.map some) z = ofMask n := by
    intro as
    induction as with
    | nil =>
      intro z hz
      simpa [cmdRun] using hz
    | cons a rest ih =>
      intro z hz
      obtain ⟨n, hn, rfl⟩ := hz
      obtain ⟨m, hm, hstep⟩ := closed n hn a
      have e : cmdRun rivalNet ((a :: rest).map some) (ofMask n) =
          cmdRun rivalNet (rest.map some) (step rivalNet a (ofMask n)) := by
        simp [cmdRun, cmdStep]
      rw [e]
      exact ih _ ⟨m, hm, hstep⟩
  intro c as h
  obtain ⟨n, hn, he⟩ := keep as (e4HeldStates c) (heldIn c)
  exact notIn n hn (he ▸ h)

/-- 6. The knock from the fifth rest never comes to rest; its four steps turn every mark. -/
theorem the_knock_from_the_fifth_rest :
    run rivalNet true fifthRest 4 = (fun i => !fifthRest i) ∧
      (∀ t, step rivalNet true (run rivalNet true fifthRest t) ≠ run rivalNet true fifthRest t) ∧
      (∀ p q : Fin 8, xor (decide (run rivalNet true fifthRest 4 p ≠ fifthRest p))
        (decide (run rivalNet true fifthRest 4 q ≠ fifthRest q)) = false) := by
  have four : run rivalNet true fifthRest 4 = (fun i => !fifthRest i) := by
    decide +kernel
  have s0 : step rivalNet true fifthRest = ofMask 0 := by decide +kernel
  have s1 : step rivalNet true (ofMask 0) = ofMask 238 := by decide +kernel
  have s2 : step rivalNet true (ofMask 238) = ofMask 0 := by decide +kernel
  have inv : ∀ t, run rivalNet true fifthRest t = fifthRest ∨ run rivalNet true fifthRest t = ofMask 0 ∨
      run rivalNet true fifthRest t = ofMask 238 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ k ih =>
      have e : run rivalNet true fifthRest (k + 1) = step rivalNet true (run rivalNet true fifthRest k) := by
        simp only [run]
        exact Function.iterate_succ_apply' _ _ _
      rw [e]
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl s0)
      · exact Or.inr (Or.inr s1)
      · exact Or.inr (Or.inl s2)
  refine ⟨four, ?_, ?_⟩
  · intro t
    rcases inv t with h | h | h <;> rw [h]
    · rw [s0]
      decide +kernel
    · rw [s1]
      decide +kernel
    · rw [s2]
      decide +kernel
  · intro p q
    rw [four]
    simp

/-- 7. The rival fails each reading of records 201 and 205 at every rest. -/
theorem the_rival_fails_every_reading :
    ¬ RestsHeld rivalNet e4HeldStates ∧ ¬ ReachedRestsHeld rivalNet e4HeldStates ∧
      (∀ p q : Fin 8, ¬ KnockTurnsAQuarterAtEveryRest rivalNet p q) ∧
      (∀ σ : Equiv.Perm (Fin 8), ¬ TwoKnocksRenamedAtEveryRest rivalNet σ) := by
  obtain ⟨hrest, hnot, _, _⟩ := the_fifth_rest
  obtain ⟨_, hnever, _⟩ := the_knock_from_the_fifth_rest
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨c, hc1, hc2⟩ := h false fifthRest hrest
    exact hnot c ⟨hc1, hc2⟩
  · intro h
    have hw := (sign_turns_reach_the_fifth_rest).1
    obtain ⟨d, hd1, hd2⟩ := h 2 _ false (by rw [hw]; exact hrest)
    rw [hw] at hd2
    exact hnot d ⟨hd1, hd2⟩
  · intro p q h
    obtain ⟨T, hT, _⟩ := h false fifthRest hrest
    exact hnever T hT
  · intro σ h
    obtain ⟨T, _, hT, _⟩ := h false fifthRest hrest
    exact hnever T hT

/-- 8. E4 meets each reading. -/
theorem E4_meets_every_reading :
    RestsHeld e4Net e4HeldStates ∧ ReachedRestsHeld e4Net e4HeldStates ∧
      KnockTurnsAQuarterAtEveryRest e4Net 3 7 ∧ TwoKnocksRenamedAtEveryRest e4Net halfTurnPerm := by
  have hR : RestsHeld e4Net e4HeldStates := fun a z hz => e4_has_exactly_four_held_states a z hz
  refine ⟨hR, ?_, ?_, ?_⟩
  · intro c cs a h
    exact hR a _ h
  · intro a z hz
    obtain ⟨c, rfl, rfl⟩ := hR a z hz
    refine ⟨4, ?_, ?_⟩ <;> fin_cases c <;> decide +kernel
  · intro a z hz
    obtain ⟨c, rfl, rfl⟩ := hR a z hz
    refine ⟨4, 4, ?_, ?_, ?_⟩
    · fin_cases c <;> decide +kernel
    · fin_cases c <;> decide +kernel
    · intro i
      fin_cases c <;> fin_cases i <;> decide +kernel

/-- 9. **Of the two drawings at sixteen connections, E4 alone meets records 201 and 205 read at every rest.** -/
theorem of_the_two_at_sixteen_E4_alone_meets_records_201_and_205_at_every_rest :
    connections e4Net = 16 ∧ connections rivalNet = 16 ∧
      (RestsHeld e4Net e4HeldStates ∧ KnockTurnsAQuarterAtEveryRest e4Net 3 7 ∧
        TwoKnocksRenamedAtEveryRest e4Net halfTurnPerm) ∧
      (¬ RestsHeld rivalNet e4HeldStates ∧ (∀ p q : Fin 8, ¬ KnockTurnsAQuarterAtEveryRest rivalNet p q) ∧
        ∀ σ : Equiv.Perm (Fin 8), ¬ TwoKnocksRenamedAtEveryRest rivalNet σ) := by
  obtain ⟨_, h16r, h16e, _⟩ := rival_crosses_over_two_things_and_ties_E4_at_sixteen
  obtain ⟨e1, _, e3, e4⟩ := E4_meets_every_reading
  obtain ⟨r1, _, r3, r4⟩ := the_rival_fails_every_reading
  exact ⟨h16e, h16r, ⟨e1, e3, e4⟩, ⟨r1, r3, r4⟩⟩

end APFSib.FifthRest
