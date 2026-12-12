/-
APF Foundation Ledger — theorem node (Sib, counting pass 1, 2026-12-11; not gated, not reviewed)
name: APFSib_counting_by_halves_needs_memory_and_turns_now_and_next_by_a_quarter_and_the_square_roots_of_crossing_both_are_exactly_the_two_quarter_turns
title: Counting by halves needs memory and turns now and next by a quarter, and the square roots of crossing both are exactly the two quarter turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 07:48 ("Been thinking about the Spencer brown modulator. Let's derive it from
 first principals."). Laws of Form, Chapter 11: E3 (the crossing fed back), the modulator E4, and p. 65 ("counting
 is the contrary of remembering"); Chapter 11 is in the basement (ruling of 26 November).
status: PROVED (standard axioms). Of any readings; no circuit is assumed.
statement: (1) The clock comes back in two. (2) No counter by halves of the clock is a function of the clock's reading: counting
 needs memory. (3) A counter by halves turns its now-and-next pair by the quarter turn at every step, and conversely.
 (4) Two quarter turns cross both readings, four put them back, and no fewer hold any pair still. (5) The maps on a
 pair of readings whose square crosses both are exactly the quarter turn and its other sense. (6) Read as signs, the
 quarter turn multiplies the pair's Gaussian number by minus i, and crossing both by minus one.
note: Item (3) is the counting form of Sib's file of 3 December (a pair of readings steps by the quarter turn along a step
 exactly when some reading is turned over by the step done twice), on the master. New here: (2), (5), and (6) in this
 form. So the quarter turn, i, is forced by counting by halves, up to its sense, which stays a named convention.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CountingByHalvesTheClockOfTheCrossingFedBackACounterByHalvesTheQuarterTurnOnNowAndNextAndPairsReadAsSigns

set_option autoImplicit false

namespace APFSib.Counting

/-- **1.** The clock's own square is no turn: two steps of the crossing fed back put it back. -/
theorem the_clock_comes_back_in_two (x : ℕ → Bool) (h : Clock x) (t : ℕ) : x (t + 2) = x t := by
  rw [h (t + 1), h t, Bool.not_not]

/-- **2. Counting needs memory.** No counter by halves of the clock is a function of the clock's reading. -/
theorem a_counter_by_halves_is_no_function_of_the_clock (x o : ℕ → Bool) (hx : Clock x)
    (ho : HalvesTheClock o) : ¬ ∃ f : Bool → Bool, ∀ t, o t = f (x t) := by
  rintro ⟨f, hf⟩
  have h := ho 0
  rw [hf 2, hf 0, the_clock_comes_back_in_two x hx 0] at h
  cases f (x 0) <;> simp at h

/-- **3. A counter by halves turns its pair of readings, now and next, by the quarter turn at every step.** -/
theorem a_counter_by_halves_turns_now_and_next_by_a_quarter (o : ℕ → Bool) (ho : HalvesTheClock o) (t : ℕ) :
    (o (t + 1), o (t + 2)) = quarter (o t, o (t + 1)) := by
  simp [quarter, ho t]

/-- And conversely: a reading whose now-and-next pair steps by the quarter turn counts the clock by halves. -/
theorem stepping_by_the_quarter_turn_is_counting_by_halves (o : ℕ → Bool)
    (h : ∀ t, (o (t + 1), o (t + 2)) = quarter (o t, o (t + 1))) : HalvesTheClock o := by
  intro t
  have := congrArg Prod.snd (h t)
  simpa [quarter] using this

/-- **4.** Two quarter turns cross both readings, four put them back, and no fewer than four do; the quarter turn
holds no pair still. -/
theorem the_quarter_turn_squared_crosses_both : ∀ p, quarter (quarter p) = crossBoth p := by decide
theorem the_quarter_turn_comes_back_in_four : ∀ p, quarter (quarter (quarter (quarter p))) = p := by decide
theorem the_quarter_turn_holds_no_pair_still : ∀ p, quarter p ≠ p := by decide
theorem two_quarter_turns_hold_no_pair_still : ∀ p, quarter (quarter p) ≠ p := by decide

/-- **5. The quarter turn is forced, up to its sense.** The maps on a pair of readings whose square crosses both
are exactly the quarter turn and the other sense of it. -/
theorem the_square_roots_of_crossing_both_are_the_two_quarter_turns (f : Bool × Bool → Bool × Bool) :
    (∀ p, f (f p) = crossBoth p) ↔ f = quarter ∨ f = quarter' := by
  constructor
  · intro h
    have key : ∀ g : Bool × Bool → Bool × Bool, (∀ p, g (g p) = crossBoth p) → g = quarter ∨ g = quarter' := by
      decide +kernel
    exact key f h
  · rintro (rfl | rfl) <;> decide

/-- **6. Read as signs, the quarter turn is the quarter turn of the Gaussian numbers:** the pair's number is
multiplied by minus i, and two steps multiply it by minus one. -/
theorem read_as_signs_the_quarter_turn_multiplies_by_minus_i :
    ∀ p, asNumber (quarter p) = -⟨0, 1⟩ * asNumber p := by
  decide +kernel

theorem read_as_signs_crossing_both_multiplies_by_minus_one : ∀ p, asNumber (crossBoth p) = -asNumber p := by
  decide +kernel

end APFSib.Counting
