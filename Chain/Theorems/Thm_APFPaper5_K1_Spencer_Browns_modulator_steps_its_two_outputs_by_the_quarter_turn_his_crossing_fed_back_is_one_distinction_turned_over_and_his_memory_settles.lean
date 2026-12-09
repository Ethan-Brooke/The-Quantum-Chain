/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles
title: Spencer-Brown's modulator of eight marks steps its two outputs by the quarter turn of this ledger; his crossing fed back is one distinction turned over again and again; his memory settles
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 17:04 Pacific time ("The turning came in with Spencer browns
 work on the mark. Go find it and bind it to the spine"). The archive's Laws of Form series, read by this
 seat on 2026-11-25 on the build machine, folder __APF Library\Prove2Me\LawsOfForm\BookSeries. Four of its
 definition files are carried into this tree unchanged and imported here:
 Def_LawsOfForm_Arithmetic (sha256 f109446bad59b884bf41c9ff15a082bd765f4884cdeea50cb3645464fe37dab3),
 Def_LawsOfForm_Algebra (8b1648b725c722466714f5952106d6aaa129cb4cc26e69bff43ef2ddb7719e5d),
 Def_LawsOfForm_Reentry (c888e60d310e6a861736606441f6bedcc60463d64d316446d7a33ef073ff31b3),
 Def_LawsOfForm_Modulator (19decfe7be7898751ee60005463ff36e152b99485b37e74013d0fc3b86a6a35b).
 The archive's statements LawsOfForm.memory_fixed_points, memory_control, oscillation and
 modulator_division (its files Thm_LawsOfForm_*.lean) were read; its proof file Sol_modulator_division.lean
 (sha256 da159b9b4cfc92052f6a27058e9a47ea7d88529ee4bd2cfd8d5a7e30a1810da5) was read and compiled by this
 seat in the sandbox on 2026-11-25 and is not carried. The proofs below are this seat's own. The archive
 cites G. Spencer-Brown, Laws of Form, Julian Press, 1972, Chapters 1 to 4 (the arithmetic) and Chapter 11
 (E1 to E4 and the circuit drawings); the book was not opened by this seat on 2026-11-25. The spine side:
 Def_APFPaper5_K1_Moves (quarterOn), Def_APFPaper5_K1_TurnOverAndExchange (turnOver) and the theorem file of
 pass 182. FOUNDATION_INPUTS is not consumed. The files imported are headed at earlier revisions of the
 inputs, or carry no heading, and consume none.
consumes_inputs: none.
named_hypotheses: none. Every theorem below is about the archive's definitions and this ledger's two maps.
statement: Part 1, the arithmetic read on values. (the_two_initials_are_rules_of_the_archives_arithmetic) two
 marks side by side simplify to one, and a mark round a mark to the blank: the two rules number and order
 of the archive's Simplifies. (calling_again_is_the_same_as_calling_once, calling_sends_both_sides_to_one)
 a mark put beside a form, twice, has the value of once; and it gives every form the one value.
 (crossing_twice_is_the_same_as_not_crossing, crossing_moves) a form crossed twice has its first value, and
 crossed once never has it. (turning_one_distinction_over_is_a_crossing) turnOver of this ledger, at the
 distinction turned, is the value of the crossed form, and leaves every other distinction as it was.
 Part 2, re-entry. (the_memory_settles, the_memory_with_both_controls_unmarked_keeps,
 the_memory_with_a_control_marked_sends_both_sides_to_one) the archive's memoryStep taken twice is the same
 as once; with both controls unmarked it changes nothing; with a control marked both states go to one.
 (the_crossing_fed_back_is_one_distinction_turned_over_again_and_again) turnOver taken t times reads, at its
 distinction, as the archive's oscillator at step t, and leaves the others.
 (the_wave_put_into_the_modulator_is_the_crossing_fed_back) the input the archive's sampledTrace holds at
 sample k is that oscillator, started marked. (each_gate_of_two_is_one_mark_over_what_it_is_given,
 each_gate_of_three_is_one_mark_over_what_it_is_given) each gate of the two netlists is one cross over its
 inputs placed side by side.
 Part 3, the modulator of eight marks. (the_eight_marks_of_the_modulator) the eight gates as the archive
 types them. (eight_values_fix_a_state_of_the_modulator) a state is its eight values.
 (settled_at_unmarked_input_is_one_of_two, settled_at_marked_input_is_one_of_two) at either held input
 exactly two states are left unchanged by the gates, and they are listed.
 (the_four_settled_states_in_their_order) from each of the four, four gate steps at the other input reach
 the next, and the next is left unchanged at that input. (once_settled_a_longer_hold_changes_nothing) so any
 longer hold reaches the same state. (one_half_wave_of_the_modulator) from a state settled at one input,
 holding the other input for four gate steps or more gives a state settled at that input, whose gate 3
 reads what gate 7 read, turned over, and whose gate 7 reads what gate 3 read.
 (every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over)
 the same at every sample of the archive's sampledTrace, from any state settled at unmarked input, for
 every hold of four gate steps or more.
 (Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn) so at gates 3 and 7 each sample is
 quarterOn 3 7 of the sample before.
 (the_two_outputs_after_any_number_of_half_waves_are_the_quarter_turn_taken_that_many_times) and sample k
 reads, at gates 3 and 7, as quarterOn 3 7 taken k times on the starting state, whatever the hold.
 (what_the_archive_states_of_the_two_outputs_is_that_they_step_by_the_quarter_turn) for any run of states
 at all, the three clauses the archive states of gates 7 and 3 hold at every sample exactly when gates 3
 and 7 step by quarterOn 3 7 at every sample.
 (the_archives_statement_of_the_modulator_of_eight_marks_proved_again) the first part of the archive's
 modulator_division, from the above.
 (one_whole_wave_turns_both_outputs_over_and_two_whole_waves_bring_them_back) the input is the same again
 after two samples; both outputs are turned over after two samples and are the same again after four.
 (whether_the_two_outputs_differ_is_the_wave_put_in) at every sample, gates 3 and 7 read differently exactly
 when the input about to be held is marked. (the_first_output_is_turned_over_once_in_each_whole_wave_of_the_input)
 gate 3 is as it was after a marked hold and turned over after an unmarked one.
 (on_its_other_marks_the_modulator_is_not_the_quarter_turn_of_its_two_outputs) at gate 0 some sample is not
 quarterOn 3 7 of the sample before. (some_state_of_the_modulator_is_settled_at_unmarked_input) such a
 starting state exists.
reading: in the mark's own calculus the three kinds of step of pass 182 are all there, and each now has
 a file of the archive beside it. Calling and the memory settle, and both lose a side. The crossing, fed
 back, is one distinction turned over: the half turn. The modulator, eight marks with re-entry and the
 crossing fed back as its input, answers each change of its input with one quarter turn of its two
 outputs: the second takes what the first read, and the first takes what the second read, turned over.
 Two changes turn both outputs over, which is why the outputs come round once for every two rounds of the
 input. The two outputs hold the input and one thing more: whether they differ is the input, and the first
 output is which of the input's two rounds this is. The step is counted in changes of the input and is the same for every length of hold from four
 gate steps up; nothing here rests on a clock.
not_claimed: that the quarter turn, or any motion, is derived from the inputs; that any process of the inputs
 is this netlist; that the step of the modulator keeps no record or costs nothing (every sampled state is
 a settled state of memories, and whether a settled state of a memory is a record that is kept, in the
 sense of B06, is not typed); that the whole state of the modulator steps by a quarter turn (it does not,
 by the theorem at gate 0); anything about the modulator of six marks (a check by script on 2026-11-25
 found no pair of its gates that steps by a quarter turn; that is not a proof); anything for a hold shorter
 than four gate steps (the same script found the relation fails at holds of one, two and three); time as
 a primitive (the archive calls its timing "a declared interpretation"); anything continuous; a turn finer
 than the quarter.
-/
import Definitions.Def_LawsOfForm_Reentry
import Definitions.Def_LawsOfForm_Modulator
import Theorems.Thm_APFPaper5_K1_a_hold_that_settles_moves_nothing_one_that_undoes_itself_is_back_in_two_steps_and_the_quarter_turn_is_two_such_that_do_not_commute
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm

/-! Part 1. The two initials of the arithmetic, read on values. -/

theorem the_two_initials_are_rules_of_the_archives_arithmetic :
    Simplifies (Form.beside marked marked) marked ∧ Simplifies (Form.cross marked) Form.blank :=
  ⟨Simplifies.number, Simplifies.order⟩

theorem calling_again_is_the_same_as_calling_once (x : Form) :
    value (Form.beside marked (Form.beside marked x)) = value (Form.beside marked x) := rfl

theorem calling_sends_both_sides_to_one (x y : Form) :
    value (Form.beside marked x) = value (Form.beside marked y) := rfl

theorem crossing_twice_is_the_same_as_not_crossing (x : Form) :
    value (Form.cross (Form.cross x)) = value x := by
  show (!(!(value x))) = value x
  exact Bool.not_not _

theorem crossing_moves (x : Form) : value (Form.cross x) ≠ value x := by
  show (!(value x)) ≠ value x
  cases value x <;> decide

theorem turning_one_distinction_over_is_a_crossing {D : Type*} [DecidableEq D] (d : D)
    (v : D → Bool) (x : Form) (hx : v d = value x) :
    turnOver d v d = value (Form.cross x) ∧ ∀ c : D, c ≠ d → turnOver d v c = v c := by
  rw [turnOver_apply]
  refine ⟨?_, fun c hc => ?_⟩
  · rw [Function.update_self, hx]
    rfl
  · rw [Function.update_of_ne hc]

/-! Part 2. Re-entry: the memory, and the crossing fed back. -/

theorem the_memory_settles (a b s : Bool) :
    memoryStep a b (memoryStep a b s) = memoryStep a b s := by
  cases a <;> cases b <;> cases s <;> rfl

theorem the_memory_with_both_controls_unmarked_keeps (s : Bool) : memoryStep false false s = s := by
  cases s <;> rfl

theorem the_memory_with_a_control_marked_sends_both_sides_to_one (a b : Bool)
    (h : a = true ∨ b = true) : memoryStep a b false = memoryStep a b true := by
  cases a <;> cases b <;> first | rfl | (rcases h with h | h <;> exact Bool.noConfusion h)

theorem the_crossing_fed_back_is_one_distinction_turned_over_again_and_again {D : Type*}
    [DecidableEq D] (d : D) (v : D → Bool) (t : Nat) :
    ((turnOver d)^[t] v) d = oscillator (v d) t ∧
      ∀ c : D, c ≠ d → ((turnOver d)^[t] v) c = v c := by
  induction t with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', turnOver_apply]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Function.update_self, ih.1]
      rfl
    · rw [Function.update_of_ne hc]
      exact ih.2 c hc

theorem the_wave_put_into_the_modulator_is_the_crossing_fed_back (k : Nat) :
    decide (k % 2 = 0) = oscillator true k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show decide ((k + 1) % 2 = 0) = !(oscillator true k)
    rw [← ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      rw [h, h']
      rfl
    · have h' : (k + 1) % 2 = 0 := by omega
      rw [h, h']
      rfl

theorem each_gate_of_two_is_one_mark_over_what_it_is_given (x y : Form) :
    nor2 (value x) (value y) = value (Form.cross (Form.beside x y)) := rfl

theorem each_gate_of_three_is_one_mark_over_what_it_is_given (x y z : Form) :
    nor3 (value x) (value y) (value z) = value (Form.cross (Form.beside (Form.beside x y) z)) := rfl

/-! Part 3. The modulator of eight marks. -/

theorem the_eight_marks_of_the_modulator (a : Bool) (s : Fin 8 → Bool) :
    eightStep a s 0 = nor2 a (s 7) ∧ eightStep a s 1 = nor2 (s 0) (s 2) ∧
      eightStep a s 2 = nor2 (s 0) (s 3) ∧ eightStep a s 3 = nor2 (s 2) (s 4) ∧
      eightStep a s 4 = nor2 a (s 6) ∧ eightStep a s 5 = nor2 (s 4) (s 3) ∧
      eightStep a s 6 = nor2 (s 1) (s 7) ∧ eightStep a s 7 = nor2 (s 6) (s 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eight_values_fix_a_state_of_the_modulator (s : Fin 8 → Bool) (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (e0 : s 0 = b0) (e1 : s 1 = b1) (e2 : s 2 = b2) (e3 : s 3 = b3) (e4 : s 4 = b4) (e5 : s 5 = b5)
    (e6 : s 6 = b6) (e7 : s 7 = b7) : s = ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7

theorem settled_at_unmarked_input_is_one_of_two (s : Fin 8 → Bool) (hs : eightStep false s = s) :
    s = ![false, false, true, false, true, false, false, true] ∨
      s = ![true, false, false, true, false, false, true, false] := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      nor2 false b7 = b0 → nor2 b0 b2 = b1 → nor2 b0 b3 = b2 → nor2 b2 b4 = b3 →
      nor2 false b6 = b4 → nor2 b4 b3 = b5 → nor2 b1 b7 = b6 → nor2 b6 b5 = b7 →
      (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false ∧
        b7 = true) ∨
      (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = true ∧
        b7 = false) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      cases b7 <;> decide
  rcases key (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (congrFun hs 0) (congrFun hs 1)
      (congrFun hs 2) (congrFun hs 3) (congrFun hs 4) (congrFun hs 5) (congrFun hs 6)
      (congrFun hs 7) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  · exact Or.inl (eight_values_fix_a_state_of_the_modulator s _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5 e6 e7)
  · exact Or.inr (eight_values_fix_a_state_of_the_modulator s _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5 e6 e7)

theorem settled_at_marked_input_is_one_of_two (s : Fin 8 → Bool) (hs : eightStep true s = s) :
    s = ![false, false, true, false, false, true, true, false] ∨
      s = ![false, true, false, true, false, false, false, true] := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      nor2 true b7 = b0 → nor2 b0 b2 = b1 → nor2 b0 b3 = b2 → nor2 b2 b4 = b3 →
      nor2 true b6 = b4 → nor2 b4 b3 = b5 → nor2 b1 b7 = b6 → nor2 b6 b5 = b7 →
      (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧ b5 = true ∧ b6 = true ∧
        b7 = false) ∨
      (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧
        b7 = true) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      cases b7 <;> decide
  rcases key (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (congrFun hs 0) (congrFun hs 1)
      (congrFun hs 2) (congrFun hs 3) (congrFun hs 4) (congrFun hs 5) (congrFun hs 6)
      (congrFun hs 7) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  · exact Or.inl (eight_values_fix_a_state_of_the_modulator s _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5 e6 e7)
  · exact Or.inr (eight_values_fix_a_state_of_the_modulator s _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4 e5 e6 e7)

theorem the_four_settled_states_in_their_order :
    (settle eightStep true 4 ![false, false, true, false, true, false, false, true] =
        ![false, false, true, false, false, true, true, false] ∧
      eightStep true ![false, false, true, false, false, true, true, false] =
        ![false, false, true, false, false, true, true, false]) ∧
    (settle eightStep false 4 ![false, false, true, false, false, true, true, false] =
        ![true, false, false, true, false, false, true, false] ∧
      eightStep false ![true, false, false, true, false, false, true, false] =
        ![true, false, false, true, false, false, true, false]) ∧
    (settle eightStep true 4 ![true, false, false, true, false, false, true, false] =
        ![false, true, false, true, false, false, false, true] ∧
      eightStep true ![false, true, false, true, false, false, false, true] =
        ![false, true, false, true, false, false, false, true]) ∧
    (settle eightStep false 4 ![false, true, false, true, false, false, false, true] =
        ![false, false, true, false, true, false, false, true] ∧
      eightStep false ![false, false, true, false, true, false, false, true] =
        ![false, false, true, false, true, false, false, true]) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (funext i; fin_cases i <;> rfl)

theorem once_settled_a_longer_hold_changes_nothing {n : Nat}
    (step : Bool → (Fin n → Bool) → Fin n → Bool) (a : Bool) (s f : Fin n → Bool)
    (h4 : settle step a 4 s = f) (hf : step a f = f) (k : Nat) (hk : 4 ≤ k) :
    settle step a k s = f := by
  induction k, hk using Nat.le_induction with
  | base => exact h4
  | succ k hk ih =>
    show step a (settle step a k s) = f
    rw [ih, hf]

theorem one_half_wave_of_the_modulator (a : Bool) (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool)
    (hs : eightStep (!a) s = s) :
    eightStep a (settle eightStep a hold s) = settle eightStep a hold s ∧
      settle eightStep a hold s 3 = !(s 7) ∧ settle eightStep a hold s 7 = s 3 := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩⟩ := the_four_settled_states_in_their_order
  cases a
  · rcases settled_at_marked_input_is_one_of_two s hs with rfl | rfl
    · rw [once_settled_a_longer_hold_changes_nothing eightStep false _ _ p2 q2 hold hh]
      exact ⟨q2, rfl, rfl⟩
    · rw [once_settled_a_longer_hold_changes_nothing eightStep false _ _ p4 q4 hold hh]
      exact ⟨q4, rfl, rfl⟩
  · rcases settled_at_unmarked_input_is_one_of_two s hs with rfl | rfl
    · rw [once_settled_a_longer_hold_changes_nothing eightStep true _ _ p1 q1 hold hh]
      exact ⟨q1, rfl, rfl⟩
    · rw [once_settled_a_longer_hold_changes_nothing eightStep true _ _ p3 q3 hold hh]
      exact ⟨q3, rfl, rfl⟩

theorem every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
    (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    eightStep (decide (k % 2 = 0)) (sampledTrace eightStep hold s (k + 1)) =
        sampledTrace eightStep hold s (k + 1) ∧
      sampledTrace eightStep hold s (k + 1) 3 = !(sampledTrace eightStep hold s k 7) ∧
      sampledTrace eightStep hold s (k + 1) 7 = sampledTrace eightStep hold s k 3 := by
  have inv : ∀ j : Nat, eightStep (!(decide (j % 2 = 0))) (sampledTrace eightStep hold s j) =
      sampledTrace eightStep hold s j := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih =>
      have e : (!(decide ((j + 1) % 2 = 0))) = decide (j % 2 = 0) := by
        rcases Nat.mod_two_eq_zero_or_one j with h | h
        · have h' : (j + 1) % 2 = 1 := by omega
          rw [h, h']
          rfl
        · have h' : (j + 1) % 2 = 0 := by omega
          rw [h, h']
          rfl
      rw [e]
      exact (one_half_wave_of_the_modulator (decide (j % 2 = 0)) hold hh _ ih).1
  exact one_half_wave_of_the_modulator (decide (k % 2 = 0)) hold hh _ (inv k)

theorem Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn (hold : Nat)
    (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    sampledTrace eightStep hold s (k + 1) 3 =
        quarterOn (3 : Fin 8) 7 (sampledTrace eightStep hold s k) 3 ∧
      sampledTrace eightStep hold s (k + 1) 7 =
        quarterOn (3 : Fin 8) 7 (sampledTrace eightStep hold s k) 7 := by
  obtain ⟨_, h3, h7⟩ :=
    every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
      hold hh s hs k
  obtain ⟨q3, q7, _⟩ := quarterOn_apply (3 : Fin 8) 7 (by decide) (sampledTrace eightStep hold s k)
  exact ⟨by rw [h3, q3], by rw [h7, q7]⟩

theorem the_two_outputs_after_any_number_of_half_waves_are_the_quarter_turn_taken_that_many_times
    (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    sampledTrace eightStep hold s k 3 = ((quarterOn (3 : Fin 8) 7)^[k] s) 3 ∧
      sampledTrace eightStep hold s k 7 = ((quarterOn (3 : Fin 8) 7)^[k] s) 7 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨_, h3, h7⟩ :=
      every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
        hold hh s hs k
    obtain ⟨q3, q7, _⟩ :=
      quarterOn_apply (3 : Fin 8) 7 (by decide) ((quarterOn (3 : Fin 8) 7)^[k] s)
    rw [Function.iterate_succ_apply']
    exact ⟨by rw [h3, q3, ih.2], by rw [h7, q7, ih.1]⟩

theorem what_the_archive_states_of_the_two_outputs_is_that_they_step_by_the_quarter_turn
    (X : Nat → Fin 8 → Bool) :
    (∀ k, X (k + 4) 7 = X k 7 ∧ X (k + 2) 7 = !(X k 7) ∧ X (k + 1) 7 = X k 3) ↔
      ∀ k, X (k + 1) 3 = quarterOn (3 : Fin 8) 7 (X k) 3 ∧
        X (k + 1) 7 = quarterOn (3 : Fin 8) 7 (X k) 7 := by
  constructor
  · intro h k
    obtain ⟨q3, q7, _⟩ := quarterOn_apply (3 : Fin 8) 7 (by decide) (X k)
    rw [q3, q7]
    exact ⟨by rw [← (h (k + 1)).2.2, (h k).2.1], (h k).2.2⟩
  · intro h k
    have step : ∀ j, X (j + 1) 3 = !(X j 7) ∧ X (j + 1) 7 = X j 3 := by
      intro j
      obtain ⟨q3, q7, _⟩ := quarterOn_apply (3 : Fin 8) 7 (by decide) (X j)
      exact ⟨by rw [(h j).1, q3], by rw [(h j).2, q7]⟩
    have two : ∀ j, X (j + 2) 7 = !(X j 7) := fun j => by
      rw [(step (j + 1)).2, (step j).1]
    refine ⟨?_, two k, (step k).2⟩
    have e := two (k + 2)
    rw [two k, Bool.not_not] at e
    exact e

theorem the_archives_statement_of_the_modulator_of_eight_marks_proved_again (hold : Nat)
    (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    sampledTrace eightStep hold s (k + 4) 7 = sampledTrace eightStep hold s k 7 ∧
      sampledTrace eightStep hold s (k + 2) 7 = !(sampledTrace eightStep hold s k 7) ∧
      sampledTrace eightStep hold s (k + 1) 7 = sampledTrace eightStep hold s k 3 :=
  (what_the_archive_states_of_the_two_outputs_is_that_they_step_by_the_quarter_turn
    (sampledTrace eightStep hold s)).2
    (Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn hold hh s hs) k

theorem one_whole_wave_turns_both_outputs_over_and_two_whole_waves_bring_them_back (hold : Nat)
    (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    decide ((k + 2) % 2 = 0) = decide (k % 2 = 0) ∧
      (sampledTrace eightStep hold s (k + 2) 3 = !(sampledTrace eightStep hold s k 3) ∧
        sampledTrace eightStep hold s (k + 2) 7 = !(sampledTrace eightStep hold s k 7)) ∧
      (sampledTrace eightStep hold s (k + 4) 3 = sampledTrace eightStep hold s k 3 ∧
        sampledTrace eightStep hold s (k + 4) 7 = sampledTrace eightStep hold s k 7) := by
  have step := fun j =>
    every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
      hold hh s hs j
  have two3 : ∀ j, sampledTrace eightStep hold s (j + 2) 3 = !(sampledTrace eightStep hold s j 3) :=
    fun j => by rw [(step (j + 1)).2.1, (step j).2.2]
  have two7 : ∀ j, sampledTrace eightStep hold s (j + 2) 7 = !(sampledTrace eightStep hold s j 7) :=
    fun j => by rw [(step (j + 1)).2.2, (step j).2.1]
  refine ⟨?_, ⟨two3 k, two7 k⟩, ?_, ?_⟩
  · have e : (k + 2) % 2 = k % 2 := by omega
    rw [e]
  · have e := two3 (k + 2)
    rw [two3 k, Bool.not_not] at e
    exact e
  · have e := two7 (k + 2)
    rw [two7 k, Bool.not_not] at e
    exact e

theorem whether_the_two_outputs_differ_is_the_wave_put_in (hold : Nat) (hh : 4 ≤ hold)
    (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    xor (sampledTrace eightStep hold s k 3) (sampledTrace eightStep hold s k 7) =
      decide (k % 2 = 0) := by
  induction k with
  | zero => rcases settled_at_unmarked_input_is_one_of_two s hs with rfl | rfl <;> rfl
  | succ k ih =>
    obtain ⟨_, h3, h7⟩ :=
      every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
        hold hh s hs k
    have e : decide ((k + 1) % 2 = 0) = !(decide (k % 2 = 0)) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h' : (k + 1) % 2 = 1 := by omega
        rw [h, h']
        rfl
      · have h' : (k + 1) % 2 = 0 := by omega
        rw [h, h']
        rfl
    rw [h3, h7, e, ← ih]
    cases sampledTrace eightStep hold s k 3 <;> cases sampledTrace eightStep hold s k 7 <;> rfl

theorem the_first_output_is_turned_over_once_in_each_whole_wave_of_the_input (hold : Nat)
    (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) (k : Nat) :
    sampledTrace eightStep hold s (k + 1) 3 =
      xor (sampledTrace eightStep hold s k 3) (!(decide (k % 2 = 0))) := by
  obtain ⟨_, h3, _⟩ :=
    every_sampled_state_is_settled_and_the_second_output_takes_the_first_and_the_first_the_second_turned_over
      hold hh s hs k
  rw [h3, ← whether_the_two_outputs_differ_is_the_wave_put_in hold hh s hs k]
  cases sampledTrace eightStep hold s k 3 <;> cases sampledTrace eightStep hold s k 7 <;> rfl

theorem on_its_other_marks_the_modulator_is_not_the_quarter_turn_of_its_two_outputs (hold : Nat)
    (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) :
    ∃ k, sampledTrace eightStep hold s (k + 1) 0 ≠
      quarterOn (3 : Fin 8) 7 (sampledTrace eightStep hold s k) 0 := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨_, _⟩⟩ := the_four_settled_states_in_their_order
  have other : ∀ w : Fin 8 → Bool, quarterOn (3 : Fin 8) 7 w 0 = w 0 := fun w =>
    (quarterOn_apply (3 : Fin 8) 7 (by decide) w).2.2 0 (by decide) (by decide)
  rcases settled_at_unmarked_input_is_one_of_two s hs with rfl | rfl
  · refine ⟨1, ?_⟩
    have e1 : sampledTrace eightStep hold ![false, false, true, false, true, false, false, true] 1 =
        ![false, false, true, false, false, true, true, false] :=
      once_settled_a_longer_hold_changes_nothing eightStep true _ _ p1 q1 hold hh
    have e2 : sampledTrace eightStep hold ![false, false, true, false, true, false, false, true] 2 =
        ![true, false, false, true, false, false, true, false] := by
      show settle eightStep false hold
        (sampledTrace eightStep hold ![false, false, true, false, true, false, false, true] 1) = _
      rw [e1]
      exact once_settled_a_longer_hold_changes_nothing eightStep false _ _ p2 q2 hold hh
    rw [other, e1, e2]
    decide
  · refine ⟨0, ?_⟩
    have e1 : sampledTrace eightStep hold ![true, false, false, true, false, false, true, false] 1 =
        ![false, true, false, true, false, false, false, true] :=
      once_settled_a_longer_hold_changes_nothing eightStep true _ _ p3 q3 hold hh
    have e0 : sampledTrace eightStep hold ![true, false, false, true, false, false, true, false] 0 =
        ![true, false, false, true, false, false, true, false] := rfl
    rw [other, e1, e0]
    decide

theorem some_state_of_the_modulator_is_settled_at_unmarked_input :
    ∃ s : Fin 8 → Bool, eightStep false s = s :=
  ⟨_, the_four_settled_states_in_their_order.2.2.2.2⟩

end APFPaper5.K1
