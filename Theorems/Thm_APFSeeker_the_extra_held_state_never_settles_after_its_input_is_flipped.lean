/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_extra_held_state_never_settles_after_its_input_is_flipped
title: A single knock from the extra held state produces an endless two-cycle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The row 1527 simultaneous update and the extra fixed point of the second binary drawing in pass 184.
statement: The extra state is fixed at the unmarked input. After one knock the run alternates between all off and six marks on. No finite number of updates reaches a fixed state.
-/
import Theorems.Thm_APFSeeker_a_second_eight_satisfies_the_half_turn_and_has_an_extra_held_state

set_option autoImplicit false

namespace Seeker.Extra184
open APFSib.EightMarks

/-- The first update clears all marks. Thereafter every other update lights all but zero and three. -/
theorem alternates (t : ℕ) :
    run other true ![true, false, false, true, false, false, false, false] (t + 1) =
      if t % 2 = 0 then ![false, false, false, false, false, false, false, false]
      else ![false, true, true, false, true, true, true, true] := by
  have next (z : Fin 8 → Bool) (k : ℕ) :
      run other true z (k + 1) = step other true (run other true z k) :=
    Function.iterate_succ_apply' _ _ _
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [next, ih]
    split_ifs <;> first | omega | decide +kernel

/-- After flipping the input of the state in extraFixed the new input never holds its reached state. -/
theorem noRest : ∀ t : ℕ,
    step other true (run other true ![true, false, false, true, false, false, false, false] t) ≠
      run other true ![true, false, false, true, false, false, false, false] t := by
  rintro (_ | t)
  · decide +kernel
  · rw [alternates]
    split <;> decide +kernel

end Seeker.Extra184
