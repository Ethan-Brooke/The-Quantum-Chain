/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_extra_state_fails_a_settling_knock_and_E4_always_settles
title: Every fixed start of E4 settles after a knock and the other drawing fails this test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib rows 1530, 1563 and 1566. The exceptional input state alternates forever after flipping the input.
statement: A complete cycle that exhausts all held starts gives settling. Settling is invariant under renaming. E4 settles from every held start and the second drawing has a concrete failing start.
-/
import Definitions.Def_APFSeeker_KnockingEveryHeldInputStatePair
import Theorems.Thm_APFSeeker_the_extra_held_state_never_settles_after_its_input_is_flipped
import Definitions.Def_APFSeeker_ThePossibleWiringsAtEachStepOfAFourKnockRun
import Theorems.Thm_APFSib_with_C_dropped_eight_is_still_the_least_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_and_has_the_half_turn
import Theorems.Thm_APFSib_exactly_four_held_states_does_not_force_eight_six_marks_meet_A_B_Q_C_with_exactly_four_so_do_seven_crosses_over_two_things_sevenNet_has_five_E4_has_four

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem fromFour {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (ha : Halves w h) (hf : exactlyFour w h) : settles w := by
  intro a z fixed
  obtain ⟨c,rfl,rfl⟩ := hf a z fixed
  have swap : (!inputAt c) = inputAt (c+1) := by fin_cases c <;> decide
  obtain ⟨t,arrival⟩ := ha.2.1 c
  refine ⟨t,?_⟩
  rw [swap,arrival]
  exact ha.1 (c+1)

theorem transport {n : ℕ} (w : Net n) (τ : Equiv.Perm (Fin n))
    (ok : settles w) : settles (relabelNet τ w) := by
  intro a y fixed
  let z := y ∘ τ
  have e : y = z ∘ τ.symm := by funext i; simp [z]
  rw [e,step_relabel] at fixed
  have fs : step w a z = z := by
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun fixed (τ i)
  obtain ⟨t,stable⟩ := ok a z fs
  refine ⟨t,?_⟩
  rw [e,run_relabel,step_relabel,stable]

theorem extraFails : ¬ settles Extra184.other := by
  intro rest
  obtain ⟨t,bad⟩ := rest false _ Extra184.extraFixed
  exact Extra184.noRest t bad

theorem e4Settles : settles e4Net := by
  intro a z hs
  obtain ⟨c,rfl,rfl⟩ := e4_has_exactly_four_held_states a z hs
  exact ⟨4,by fin_cases c <;> decide +kernel⟩

theorem lower {n : ℕ} (w : Net n) (h : turns w) : 8 ≤ n := by
  by_contra! small
  exact eight_is_the_least_without_C.2 n small w h

theorem possible : turns e4Net ∧ binary e4Net ∧ settles e4Net :=
  ⟨e4_meets_A_B_Q_and_S,by unfold binary; decide,e4Settles⟩

end Seeker.Force184
