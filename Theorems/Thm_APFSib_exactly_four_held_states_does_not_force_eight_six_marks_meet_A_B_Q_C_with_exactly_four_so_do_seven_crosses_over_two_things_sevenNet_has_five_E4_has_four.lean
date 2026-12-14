/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-14; research for the tree under record 196)
name: APFSib_exactly_four_held_states_does_not_force_eight_six_marks_meet_A_B_Q_C_with_exactly_four_so_do_seven_crosses_over_two_things_sevenNet_has_five_E4_has_four
title: Exactly four held states does not force eight: six marks meet A, B, Q and C with exactly four held states,
 and so do seven crosses over at most two things; sevenNet has five; E4 has four
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 08:10 Pacific: "R1 (a), R2 (b), D1 yes". D1, the builder's direction of
 07:50: test what "exactly four held states" gives (the Auditor's point 165). Used: this packet's definitions of
 networks of marks (Net, step, run, inputAt, Halves, ReadByTwo, QuarterTurns, OneAtATime, e4Net), its sevenNet and
 sevenHeld, the C search's run_add and run_fixed (through the sevenNet theorem file's imports), and the held states
 e4_meets_all gives E4. Basis line: built against master 76b2c9b, BASIS 58; bears on items 1, 5, 6, 10 and
 11 and on D1; no counted end imports it.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. "Exactly four held states" is read as the Auditor put it: every pair of an input and a state
 that the step keeps is one of the four held states at its own input,
   ∀ a z, step w a z = z → ∃ c, a = inputAt c ∧ z = h c.
 1. (six_meets_A_B_Q_C_with_exactly_four_held_states) sixNet meets A, B, Q and C at sixHeld, reading marks 0 and 1,
    and has exactly four held states.
 2. (sevenTwo_crosses_over_at_most_two_things, sevenTwo_meets_A_B_Q_C_with_exactly_four_held_states) sevenTwo, every
    mark a cross over at most two things, meets A, B, Q and C at sevenTwoHeld, reading marks 0 and 1, and has
    exactly four held states.
 3. (sevenNet_has_a_fifth_held_state) sevenNet keeps a fifth pair: at input 0, the state with marks 0 and 3
    marked, which is neither held state at input 0. So exactly four held states rules sevenNet out.
 4. (e4_has_exactly_four_held_states) E4, at the held states of e4_meets_all, has exactly four held states.
 5. (exactly_four_held_states_does_not_force_eight) So exactly four held states, with A, B, Q and C, does not force
    eight marks: six do. It cannot stand in for the half turn, the counts or the twins (items 1, 5, 10, 11).
note: By search, not typed: no network of five marks or fewer meets A, B and Q at all (brute force over every
 network, and SAT); with exactly four held states and C, no network of six crosses over at most two things does
 (SAT), while without C six such crosses do. So with exactly four held states the least is six for crosses of any
 size, with or without C; for crosses over at most two things it is seven with C and six without. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ASixMarkNetworkAndASevenMarkNetworkOfCrossesOverAtMostTwoThingsEachMeetingABQCWithExactlyFourHeldStates
import Theorems.Thm_APFSib_the_calculus_does_not_give_the_twins_a_seven_mark_network_of_crosses_over_two_things_meets_A_B_Q_C_and_has_no_twins_no_half_turn_no_counts

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. sixNet meets A, B, Q and C, and has exactly four held states. -/
theorem six_meets_A_B_Q_C_with_exactly_four_held_states :
    Halves sixNet sixHeld ∧ ReadByTwo sixHeld 0 1 ∧ QuarterTurns sixHeld 0 1 ∧ OneAtATime sixNet sixHeld ∧
      ∀ (a : Bool) (z : Fin 6 → Bool), step sixNet a z = z → ∃ c : Fin 4, a = inputAt c ∧ z = sixHeld c := by
  have held : ∀ c : Fin 4, step sixNet (inputAt c) (sixHeld c) = sixHeld c := by
    intro c
    fin_cases c <;> decide +kernel
  have four : ∀ c : Fin 4, run sixNet (inputAt (c + 1)) (sixHeld c) 4 = sixHeld (c + 1) := by
    intro c
    fin_cases c <;> decide +kernel
  refine ⟨⟨held, fun c => ⟨4, four c⟩, 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · unfold QuarterTurns
    decide
  · intro c t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · interval_cases t <;> fin_cases c <;> decide +kernel
    · have hfix : ∀ s, 4 ≤ s → run sixNet (inputAt (c + 1)) (sixHeld c) s = sixHeld (c + 1) := by
        intro s hs
        obtain ⟨k, rfl⟩ : ∃ k, s = 4 + k := ⟨s - 4, by omega⟩
        rw [← run_add, four c, run_fixed _ _ _ (held (c + 1))]
      rw [hfix (t + 1) (by omega), hfix t ht]
      simp
  · decide +kernel

/-- 2. Every mark of sevenTwo is a cross over at most two things. -/
theorem sevenTwo_crosses_over_at_most_two_things : ∀ i : Fin 7, (sevenTwo i).card ≤ 2 := by
  decide

/-- 2. sevenTwo meets A, B, Q and C, and has exactly four held states. -/
theorem sevenTwo_meets_A_B_Q_C_with_exactly_four_held_states :
    Halves sevenTwo sevenTwoHeld ∧ ReadByTwo sevenTwoHeld 0 1 ∧ QuarterTurns sevenTwoHeld 0 1 ∧
      OneAtATime sevenTwo sevenTwoHeld ∧
      ∀ (a : Bool) (z : Fin 7 → Bool), step sevenTwo a z = z →
        ∃ c : Fin 4, a = inputAt c ∧ z = sevenTwoHeld c := by
  have held : ∀ c : Fin 4, step sevenTwo (inputAt c) (sevenTwoHeld c) = sevenTwoHeld c := by
    intro c
    fin_cases c <;> decide +kernel
  have four : ∀ c : Fin 4, run sevenTwo (inputAt (c + 1)) (sevenTwoHeld c) 4 = sevenTwoHeld (c + 1) := by
    intro c
    fin_cases c <;> decide +kernel
  refine ⟨⟨held, fun c => ⟨4, four c⟩, 0, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
  · unfold QuarterTurns
    decide
  · intro c t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · interval_cases t <;> fin_cases c <;> decide +kernel
    · have hfix : ∀ s, 4 ≤ s → run sevenTwo (inputAt (c + 1)) (sevenTwoHeld c) s = sevenTwoHeld (c + 1) := by
        intro s hs
        obtain ⟨k, rfl⟩ : ∃ k, s = 4 + k := ⟨s - 4, by omega⟩
        rw [← run_add, four c, run_fixed _ _ _ (held (c + 1))]
      rw [hfix (t + 1) (by omega), hfix t ht]
      simp
  · decide +kernel

/-- 3. sevenNet keeps a fifth pair, so exactly four held states rules it out. -/
theorem sevenNet_has_a_fifth_held_state :
    step sevenNet false ![true, false, false, true, false, false, false] =
        ![true, false, false, true, false, false, false] ∧
      ¬ ∃ c : Fin 4, false = inputAt c ∧ ![true, false, false, true, false, false, false] = sevenHeld c := by
  constructor
  · decide +kernel
  · decide +kernel

/-- 4. E4 has exactly four held states. -/
theorem e4_has_exactly_four_held_states :
    ∀ (a : Bool) (z : Fin 8 → Bool), step e4Net a z = z →
      ∃ c : Fin 4, a = inputAt c ∧ z = (![![false, false, true, false, true, false, false, true],
        ![false, false, true, false, false, true, true, false],
        ![true, false, false, true, false, false, true, false],
        ![false, true, false, true, false, false, false, true]] : Fin 4 → Fin 8 → Bool) c := by
  decide +kernel

/-- 5. **Exactly four held states, with A, B, Q and C, does not force eight marks: six do.** -/
theorem exactly_four_held_states_does_not_force_eight :
    ∃ (w : Net 6) (h : Fin 4 → Fin 6 → Bool) (p q : Fin 6), Halves w h ∧ ReadByTwo h p q ∧
      QuarterTurns h p q ∧ OneAtATime w h ∧
      ∀ (a : Bool) (z : Fin 6 → Bool), step w a z = z → ∃ c : Fin 4, a = inputAt c ∧ z = h c :=
  ⟨sixNet, sixHeld, 0, 1, six_meets_A_B_Q_C_with_exactly_four_held_states⟩

end APFSib.EightMarks
