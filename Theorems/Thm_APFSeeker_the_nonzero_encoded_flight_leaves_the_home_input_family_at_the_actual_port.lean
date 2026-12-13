/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_nonzero_encoded_flight_leaves_the_home_input_family_at_the_actual_port
title: A nonzero encoded flight cannot finish in any of the original home input fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 native full-room flight, Seeker 136 reached port and original service, Paper 24 Supplement v1.5 and the original whole-word key union.
statement: The fixed off-home port vanishes on every home input and is nonzero after flight on the encoded nonzero family. Both original prepared settings reach such finishes.
-/
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver

set_option autoImplicit false

open APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Field134 (port out input firstSite secondSite)
open Seeker.Match128 (finished)
open Seeker.Pair083 (named83)
open Seeker.NativeFlight134 (endRoom)
namespace Seeker.Reentry137

theorem homeSilent (a b c d : ℤ) : port (input a b c d) = (0,0) := by
  have apart : firstSite ≠ site := by decide
  simp [port,input,TwoWaysGrid.onlyAtJ,apart,TwoWaysGrid.zeroJ]

theorem outside (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    ¬ ∃ a' b' c' d', out (input a b (-b) a) = input a' b' c' d' := by
  rintro ⟨a',b',c',d',h⟩
  have read := (Field134.encoded a b).1.symm.trans ((congrArg port h).trans (homeSilent a' b' c' d'))
  obtain ⟨re,im⟩ := Prod.mk.inj read
  omega

theorem originalFinishes :
    (¬ ∃ a b c d, (endRoom (finished false named83)).1.2 = input a b c d) ∧
    (¬ ∃ a b c d, (endRoom (act knock (finished false named83))).1.2 = input a b c d) := by
  rw [PhaseTest134.reachedField,PhaseTest134.originalInput,PhaseTest134.reachedField,PhaseTest134.turnedInput]
  exact ⟨outside 8 (-8) (Or.inl (by decide)),outside 8 8 (Or.inl (by decide))⟩

end Seeker.Reentry137
