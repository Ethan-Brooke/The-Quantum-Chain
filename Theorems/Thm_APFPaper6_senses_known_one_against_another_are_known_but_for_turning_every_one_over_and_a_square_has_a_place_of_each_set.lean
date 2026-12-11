/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvu, 2026-11-21; not
 gated, not reviewed, not released, not built on the build machine)
name: APFPaper6_senses_known_one_against_another_are_known_but_for_turning_every_one_over_and_a_square_has_a_place_of_each_set
title: Senses known one against another are known but for turning every one over; so where the way round of one hold against another is recorded, a process that keeps no record leaves the senses as they were or turns every one over; and a square of two pairs has a place of each of the four sets, with the senses in step going one, minus one, minus one, one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 06:10 HST: "Yes", to this seat's question "Is what is recorded the way round
 of one hold against another, and not the way round of each by itself?"
 (RULING_what_is_recorded_is_the_way_round_of_one_hold_against_another_2026-11-21). FOUNDATION_INPUTS
 revision 2026-11-20.2, B06: "A process that keeps no record changes nothing that is recorded." This
 seat's passes 146, 147 and 150.
consumes_inputs: none. B06's sentence is taken IN WORDS, as the named hypothesis hB06 on supplied data. It
 is not B06's declared Lean form, and its fidelity to the input is this seat's and is not certified.
named_hypotheses: hB06 (a process that keeps no record leaves what is recorded of every state as it was);
 hRuled (the sense of one hold times the sense of another is read off what is recorded: the ruling of
 2026-11-21 06:10 HST, as this seat types it); hsense (every sense is one or minus one). The states, the
 holds, the senses, what is recorded, the processes and the reading are SUPPLIED.
statement: (senses_known_one_against_another_are_known_but_for_turning_every_one_over) two ways of giving
 every hold a sense of one or minus one, that agree on the product for every two holds, are the same or
 differ by turning every sense over.
 (after_a_process_that_keeps_no_record_the_senses_are_as_before_or_every_one_is_turned_over) so, under
 hB06 and hRuled, after a process that keeps no record every sense is as it was, or every sense is turned
 over.
 (the_set_of_a_place_is_one_of_four) (the_sense_in_step_is_fixed_by_the_set)
 (a_step_along_all_three_axes_keeps_the_set) (a_step_along_the_second_axis_turns_the_sense_over)
 (a_step_along_the_third_axis_turns_the_sense_over)
 (the_corners_of_a_square_lie_on_four_different_sets) the four places of a unit square across the first
 axis have four different sets. (the_senses_in_step_round_a_square) the senses in step at them are that
 of the first corner, its reverse, its reverse, and that of the first corner again.
not_claimed: that a record of a hold is laid as a square; that the grid world meets hB06 or hRuled; that
 the world with every sense turned over is the world taken backwards (by hand and by machine in pass 150,
 not typed); that this is mass. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFPaper6_TheFourSetsAndTheSenseInStep
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
namespace APFPaper6.FourSets

/-- Two ways of giving every hold a sense, that agree on the product for every two holds, are the same or
differ by turning every sense over. -/
theorem senses_known_one_against_another_are_known_but_for_turning_every_one_over
    {Place : Type*} (s s' : Place → ℤ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) (hs' : ∀ x, s' x = 1 ∨ s' x = -1)
    (h : ∀ x y, s x * s y = s' x * s' y) :
    (∀ x, s' x = s x) ∨ (∀ x, s' x = - s x) := by
  by_cases hne : Nonempty Place
  · obtain ⟨x0⟩ := hne
    have key : ∀ y, s' x0 * s' y = s x0 * s y := fun y => (h x0 y).symm
    rcases hs x0 with h0 | h0 <;> rcases hs' x0 with h0' | h0'
    · left; intro y; have hy := key y; rw [h0, h0'] at hy; omega
    · right; intro y; have hy := key y; rw [h0, h0'] at hy; omega
    · right; intro y; have hy := key y; rw [h0, h0'] at hy; omega
    · left; intro y; have hy := key y; rw [h0, h0'] at hy; omega
  · left; intro x; exact absurd ⟨x⟩ hne

/-- Where the sense of one hold against another is read off what is recorded, after a process that keeps
no record every sense is as it was, or every sense is turned over. -/
theorem after_a_process_that_keeps_no_record_the_senses_are_as_before_or_every_one_is_turned_over
    {State Place Rec Process : Type*}
    (run : Process → State → State) (keepsNoRecord : Process → Prop) (recorded : State → Rec)
    (sense : State → Place → ℤ) (read : Rec → Place → Place → ℤ)
    (hsense : ∀ s x, sense s x = 1 ∨ sense s x = -1)
    (hB06 : ∀ p, keepsNoRecord p → ∀ s, recorded (run p s) = recorded s)
    (hRuled : ∀ s x y, sense s x * sense s y = read (recorded s) x y)
    (p : Process) (hp : keepsNoRecord p) (s : State) :
    (∀ x, sense (run p s) x = sense s x) ∨ (∀ x, sense (run p s) x = - sense s x) :=
  senses_known_one_against_another_are_known_but_for_turning_every_one_over (sense s)
    (sense (run p s)) (hsense s) (hsense (run p s))
    (fun x y => by rw [hRuled, hRuled, hB06 p hp s])

/-- The set of a place is one of four. -/
theorem the_set_of_a_place_is_one_of_four (i0 i1 i2 : ℤ) :
    setOfPlace i0 i1 i2 = (0, 0) ∨ setOfPlace i0 i1 i2 = (0, 1) ∨ setOfPlace i0 i1 i2 = (1, 0) ∨
      setOfPlace i0 i1 i2 = (1, 1) := by
  simp only [setOfPlace, Prod.mk.injEq]; omega

/-- The sense in step at a place is fixed by its set. -/
theorem the_sense_in_step_is_fixed_by_the_set (i0 i1 i2 : ℤ) :
    stepSense i1 i2 = if (setOfPlace i0 i1 i2).1 = (setOfPlace i0 i1 i2).2 then 1 else -1 := by
  simp only [stepSense, setOfPlace]; split_ifs <;> omega

/-- A step along all three axes at once keeps the set. -/
theorem a_step_along_all_three_axes_keeps_the_set (i0 i1 i2 : ℤ) :
    setOfPlace (i0 + 1) (i1 + 1) (i2 + 1) = setOfPlace i0 i1 i2 := by
  simp only [setOfPlace, Prod.mk.injEq]; omega

/-- A step along the second axis turns the sense in step over. -/
theorem a_step_along_the_second_axis_turns_the_sense_over (i1 i2 : ℤ) :
    stepSense (i1 + 1) i2 = - stepSense i1 i2 := by
  simp only [stepSense]; split_ifs <;> omega

/-- A step along the third axis turns the sense in step over. -/
theorem a_step_along_the_third_axis_turns_the_sense_over (i1 i2 : ℤ) :
    stepSense i1 (i2 + 1) = - stepSense i1 i2 := by
  simp only [stepSense]; split_ifs <;> omega

/-- The four places of a unit square across the first axis have four different sets. -/
theorem the_corners_of_a_square_lie_on_four_different_sets (i0 i1 i2 : ℤ) :
    setOfPlace i0 i1 i2 ≠ setOfPlace i0 (i1 + 1) i2 ∧
    setOfPlace i0 i1 i2 ≠ setOfPlace i0 i1 (i2 + 1) ∧
    setOfPlace i0 i1 i2 ≠ setOfPlace i0 (i1 + 1) (i2 + 1) ∧
    setOfPlace i0 (i1 + 1) i2 ≠ setOfPlace i0 i1 (i2 + 1) ∧
    setOfPlace i0 (i1 + 1) i2 ≠ setOfPlace i0 (i1 + 1) (i2 + 1) ∧
    setOfPlace i0 i1 (i2 + 1) ≠ setOfPlace i0 (i1 + 1) (i2 + 1) := by
  simp only [setOfPlace, ne_eq, Prod.mk.injEq]; omega

/-- Round such a square the senses in step are that of the first corner, its reverse, its reverse, and
that of the first corner again. -/
theorem the_senses_in_step_round_a_square (i1 i2 : ℤ) :
    stepSense (i1 + 1) i2 = - stepSense i1 i2 ∧ stepSense i1 (i2 + 1) = - stepSense i1 i2 ∧
      stepSense (i1 + 1) (i2 + 1) = stepSense i1 i2 := by
  simp only [stepSense]; split_ifs <;> omega

end APFPaper6.FourSets
