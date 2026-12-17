/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_a_second_eight_satisfies_the_half_turn_and_has_an_extra_held_state
title: A second binary eight has the driven quarter turns, the wiring half turn and an extra fixed state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 1527 networks of marks, row 1566 uniqueness question and the second drawing of pass 184.
statement: The second drawing satisfies A, B, Q and S. Two marks can change together, an extra state is fixed, and no renaming yields E4.
-/
import Definitions.Def_APFSeeker_TheSecondBinaryDrawingOfEightMarks
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.Extra184
open APFSib.EightMarks

/-- Each gate crosses exactly two different things. -/
theorem binary : ∀ i, (other i).card = 2 := by
  decide

/-- The four knocks settle in at most four updates. The tested pair reads 10, 11, 01 and 00. -/
theorem meets :
    Halves other orbit ∧ ReadByTwo orbit 2 4 ∧ QuarterTurns orbit 2 4 ∧ HalfTurn other orbit := by
  have held : ∀ c : Fin 4, step other (inputAt c) (orbit c) = orbit c := by
    intro c
    fin_cases c <;> decide +kernel
  have next : ∀ c : Fin 4, run other (inputAt (c + 1)) (orbit c) 4 = orbit (c + 1) := by
    intro c
    fin_cases c <;> decide +kernel
  refine ⟨⟨held, fun c => ⟨4, next c⟩, 2, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ?_, switch, ?_, ?_⟩
  · unfold QuarterTurns
    decide
  · decide +kernel
  · decide +kernel

/-- The second update of the first knock changes two marks. -/
theorem fails : ¬ OneAtATime other orbit := by
  intro h
  have stepBound := h 0 1
  revert stepBound
  decide +kernel

/-- With the input unmarked, the state with marks zero and three on is also held. -/
theorem extraFixed :
    step other false ![true, false, false, true, false, false, false, false] =
      ![true, false, false, true, false, false, false, false] := by
  decide +kernel

/-- This fixed state is outside the driven cycle. -/
theorem outside :
    ∀ c, orbit c ≠ ![true, false, false, true, false, false, false, false] := by
  decide +kernel

/-- A pair of mutually feeding gates touches the input in this drawing. No such pair exists in E4. -/
theorem different : ¬ ∃ τ : Equiv.Perm (Fin 8), relabelNet τ other = e4Net := by
  have noPair : ∀ i j, none ∈ e4Net i → some j ∈ e4Net i → some i ∉ e4Net j := by
    decide +kernel
  rintro ⟨τ, h⟩
  have part (i : Fin 8) (v : Option (Fin 8)) (hv : v ∈ other i) :
      (Equiv.optionCongr τ) v ∈ e4Net (τ i) := by
    rw [← h, relabelNet, τ.symm_apply_apply]
    exact Finset.mem_map_of_mem _ hv
  exact noPair (τ 0) (τ 4) (part 0 none (by decide))
    (part 0 (some 4) (by decide)) (part 4 (some 0) (by decide))

end Seeker.Extra184
