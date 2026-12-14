/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_two_flight_port_needs_the_remainder_on_the_general_home_field
title: The first port reading does not determine the next on general home fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 native full-room flight, Seeker 136 reached port and original service, Paper 24 Supplement v1.5 and the original whole-word key union.
statement: Two explicit nonzero home fields give the same nonzero first port and different second ports. All examples are field inputs, and original task admission is asserted separately on its named histories.
-/
import Theorems.Thm_APFSeeker_the_fixed_port_after_two_uninterrupted_flights_has_a_different_gain

set_option autoImplicit false

open Seeker.Field134 (input out port)
namespace Seeker.Reentry137

theorem sameFirstDifferentSecond (a b c d u v : ℤ) :
    port (out (input (a+3*u) (b+3*v) (c-u) (d-v))) = port (out (input a b c d)) ∧
    port (out (out (input (a+3*u) (b+3*v) (c-u) (d-v)))) =
      ((port (out (out (input a b c d)))).1-13248*u,(port (out (out (input a b c d)))).2-13248*v) := by
  rw [(Field134.twoPorts (a+3*u) (b+3*v) (c-u) (d-v)).1,(Field134.twoPorts a b c d).1,Field137.row,Field137.row]
  constructor <;> apply Prod.ext <;> dsimp <;> ring

theorem noSinglePortPredictor :
    ¬ ∃ next : (ℤ × ℤ) → (ℤ × ℤ), ∀ a b c d : ℤ,
      next (port (out (input a b c d))) = port (out (out (input a b c d))) := by
  rintro ⟨next,h⟩
  have s := h 1 0 1 0
  have t := h 4 0 0 0
  rw [(Field134.twoPorts 1 0 1 0).1,Field137.row] at s
  rw [(Field134.twoPorts 4 0 0 0).1,Field137.row] at t
  have eqIn : ((-32*1-96*1,-32*0-96*0) : ℤ × ℤ) = (-32*4-96*0,-32*0-96*0) := by decide
  have eqOut := s.symm.trans ((congrArg next eqIn).trans t)
  exact (by decide : ((-6336*1-5760*1,-6336*0-5760*0) : ℤ × ℤ) ≠ (-6336*4-5760*0,-6336*0-5760*0)) eqOut

end Seeker.Reentry137
