/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_at_nought_links_the_actions_of_word_A_with_the_knock_and_of_word_C_without_it_have_no_power_that_is_a_multiple_of_one_and_do_not_commute
title: At nought links, the actions at the origin of word A, with the knock at one place, and of word C, without it,
 have no power that is a multiple of one, and they do not commute
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:30 Pacific: "Proceed", to this seat's next step of
 22:28: type the density step of row 480. A direction; not a ruling. Row 480: what words A and C leave at the origin
 from e1 and from e2. On general knowledge, not typed: a turn of a two-part number of infinite order up to phase has
 powers that come near every turn about its axis, and the turns about two different axes generate every turn
 (the closed group they generate has a Lie algebra holding both axes, and so their bracket, and so all three).
status: PROVED, of the definitions on file. SUPPLIED: the grid's tick at nought links and the knock at one place, as in
 rows 479 and 480. Each action is read at the origin only.
statement: in words. A two by two matrix is written by its columns.
 1. Every two by two matrix of Gaussian integers M has M times M equal to its trace times M, less its determinant
    times one; so its (n + 1)-th power is seqP (n + 1) times M, less the determinant times seqP n times one, and the
    power's upper right entry is seqP (n + 1) times M's.
 2. Word A's action at the origin, with columns what it leaves from e1 and from e2, is (-3 - i, 3 + i), (1 + 3i,
    1 + 3i). Word C's is (2i, 4), (4, 2i).
 3. For every n, the (n + 1)-th power of A's action has an upper right entry that is not nought, and so does C's. So
    no power of either is a multiple of one. Read modulo five, A's seqP (n + 1) is four to the n and C's is two to
    the n, neither nought.
 4. A's action and C's do not commute.
note: What it shows. Up to a common factor, A and C are turns of a two-part number (row 480, statement 5, for A; C
 is 2i times one plus 4 times the exchange of the parts). Statement 3 says each is of infinite order up to phase.
 Statement 4 says their axes differ. BY HAND, NOT TYPED, on general knowledge: so the closed group they generate,
 up to phase, is every turn. C alone turns only about the exchange's axis, as pass 284's a + b X says; A, which needs
 the knock at one place, gives a second axis. So at nought links, with one knock at one place, the words' actions
 at the origin come near every unitary, up to a common factor. WHAT IT DOES NOT SHOW. KProcessUnitary: that asks
 every unitary approached by the action of a process on every state, and these are actions read at one place, with
 what the words leave elsewhere not read. That the knock at one place is admitted, or at what price. Anything under
 the tube form. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheActionAtAPlaceOfAWordAsAGaussianMatrixTheSequenceItsPowersRunOnAndGaussianIntegersReadModuloFive
import Theorems.Thm_APFOne_at_nought_links_six_ticks_with_one_knock_at_one_place_give_at_the_origin_two_actions_each_a_multiple_of_a_unitary_that_do_not_go_with_the_part_swap_and_without_the_knock_they_do
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge APFOne.HeldPlace

namespace APFOne.ActionAtAPlace

/-- **1. Cayley and Hamilton, for two by two matrices of Gaussian integers.** -/
theorem a_two_by_two_matrix_squared_is_its_trace_times_it_less_its_determinant
    (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    M * M = (M 0 0 + M 1 1) • M - (M 0 0 * M 1 1 - M 0 1 * M 1 0) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **1. The powers run on the sequence.** -/
theorem the_powers_of_a_two_by_two_matrix_run_on_the_sequence (M : Matrix (Fin 2) (Fin 2) GaussianInt) (n : ℕ) :
    M ^ (n + 1) = seqP (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) (n + 1) • M -
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0) * seqP (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) n) •
        (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  induction n with
  | zero => simp [seqP]
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
      a_two_by_two_matrix_squared_is_its_trace_times_it_less_its_determinant]
    refine Matrix.ext fun i j => ?_
    simp only [seqP, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **1. A power's upper right entry.** -/
theorem the_upper_right_entry_of_a_power (M : Matrix (Fin 2) (Fin 2) GaussianInt) (n : ℕ) :
    (M ^ (n + 1)) 0 1 = seqP (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) (n + 1) * M 0 1 := by
  rw [the_powers_of_a_two_by_two_matrix_run_on_the_sequence]
  simp

/-- **2. Word A's action at the origin.** -/
theorem word_As_action_at_the_origin :
    actionAt
        (runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
          (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩)
        (runThrough noLinks [.tick 0, .tick 0, .tick 1, .tick 0, .tick 1]
          (knockAt ⟨-1, 0, 0⟩ (runThrough noLinks [.tick 0] (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩) =
      !![⟨-3, -1⟩, ⟨1, 3⟩; ⟨3, 1⟩, ⟨1, 3⟩] := by
  rw [word_A_with_the_knock_before_the_second_tick.1, word_A_with_the_knock_before_the_second_tick.2]
  rfl

/-- **2. Word C's action at the origin.** -/
theorem word_Cs_action_at_the_origin :
    actionAt
        (runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩)
        (runThrough noLinks [.tick 0, .tick 0, .tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩) =
      !![⟨0, 2⟩, ⟨4, 0⟩; ⟨4, 0⟩, ⟨0, 2⟩] := by
  rw [word_C_with_no_knock.1, word_C_with_no_knock.2]
  rfl

/-- **3. No power of A's action is a multiple of one: every power's upper right entry is not nought.** -/
theorem no_power_of_word_As_action_has_a_nought_upper_right_entry (n : ℕ) :
    ((!![⟨-3, -1⟩, ⟨1, 3⟩; ⟨3, 1⟩, ⟨1, 3⟩] : Matrix (Fin 2) (Fin 2) GaussianInt) ^ (n + 1)) 0 1 ≠ 0 := by
  rw [the_upper_right_entry_of_a_power]
  refine mul_ne_zero ?_ (by decide)
  intro h
  have five : ∀ m : ℕ, toFive (seqP (⟨-3, -1⟩ + ⟨1, 3⟩) (⟨-3, -1⟩ * ⟨1, 3⟩ - ⟨1, 3⟩ * ⟨3, 1⟩) (m + 1)) = 4 ^ m := by
    have ht : toFive (⟨-3, -1⟩ + ⟨1, 3⟩) = 4 := by decide
    have hd : toFive (⟨-3, -1⟩ * ⟨1, 3⟩ - ⟨1, 3⟩ * ⟨3, 1⟩) = 0 := by decide
    intro m
    induction m with
    | zero => simp [seqP]
    | succ m ih =>
      show toFive (_ * _ - _ * _) = _
      rw [map_sub, map_mul, map_mul, ih, ht, hd, pow_succ]
      ring
  have := five n
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one] at h
  rw [h, map_zero] at this
  have u : (4 : ZMod 5) ^ n * 4 ^ n = 1 := by rw [← mul_pow, show (4 : ZMod 5) * 4 = 1 by decide, one_pow]
  rw [← this, zero_mul] at u
  exact absurd u (by decide)

/-- **3. No power of C's action is a multiple of one.** -/
theorem no_power_of_word_Cs_action_has_a_nought_upper_right_entry (n : ℕ) :
    ((!![⟨0, 2⟩, ⟨4, 0⟩; ⟨4, 0⟩, ⟨0, 2⟩] : Matrix (Fin 2) (Fin 2) GaussianInt) ^ (n + 1)) 0 1 ≠ 0 := by
  rw [the_upper_right_entry_of_a_power]
  refine mul_ne_zero ?_ (by decide)
  intro h
  have five : ∀ m : ℕ, toFive (seqP (⟨0, 2⟩ + ⟨0, 2⟩) (⟨0, 2⟩ * ⟨0, 2⟩ - ⟨4, 0⟩ * ⟨4, 0⟩) (m + 1)) = 2 ^ m := by
    have ht : toFive (⟨0, 2⟩ + ⟨0, 2⟩) = 2 := by decide
    have hd : toFive (⟨0, 2⟩ * ⟨0, 2⟩ - ⟨4, 0⟩ * ⟨4, 0⟩) = 0 := by decide
    intro m
    induction m with
    | zero => simp [seqP]
    | succ m ih =>
      show toFive (_ * _ - _ * _) = _
      rw [map_sub, map_mul, map_mul, ih, ht, hd, pow_succ]
      ring
  have := five n
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one] at h
  rw [h, map_zero] at this
  have u : (2 : ZMod 5) ^ n * 3 ^ n = 1 := by rw [← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow]
  rw [← this, zero_mul] at u
  exact absurd u (by decide)

/-- **4. A's action and C's do not commute.** -/
theorem word_As_action_and_word_Cs_do_not_commute :
    (!![⟨-3, -1⟩, ⟨1, 3⟩; ⟨3, 1⟩, ⟨1, 3⟩] : Matrix (Fin 2) (Fin 2) GaussianInt) * !![⟨0, 2⟩, ⟨4, 0⟩; ⟨4, 0⟩, ⟨0, 2⟩] ≠
      !![⟨0, 2⟩, ⟨4, 0⟩; ⟨4, 0⟩, ⟨0, 2⟩] * !![⟨-3, -1⟩, ⟨1, 3⟩; ⟨3, 1⟩, ⟨1, 3⟩] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  revert this
  decide

end APFOne.ActionAtAPlace
