/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_fixed_port_after_two_uninterrupted_flights_has_a_different_gain
title: Reading the same port after two uninterrupted flights gives a different gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Paper 24 Supplement v1.5, cross-branch matrix element; apf/recruitment.py, joint operator and selected coefficient; Seeker 134 native flights.
statement: The named port of the whole twice-evolved field has the exact input row (-6336,-5760). On the encoded Gaussian input the multiplier differs from the square of the single-flight gain, for every nonzero input.
-/
import Theorems.Thm_APFSeeker_two_uninterrupted_flights_transport_the_full_home_field
import Theorems.Thm_APFSeeker_the_native_impulse_columns_after_twenty_four_ticks_at_the_two_port_sites
import Definitions.Def_APFSeeker_TheNativeRepeatedLapsAndTheReachedRoomOfThePreparedCrossing

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open Seeker.Field134
open Seeker.NativeFlight134 (number)
namespace Seeker.Field137

theorem row (a b c d : ℤ) :
    port (out (out (input a b c d))) = (-6336*a-5760*c,-6336*b-5760*d) := by
  rw [transportedTwice]
  apply Prod.ext <;>
    simp only [port,plus,pairF,scale,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd,
      Field137.firstColumns.1,Field137.firstColumns.2,
      Field137.secondColumns.1,Field137.secondColumns.2] <;> ring

theorem encodedTwice (z : GaussianInt) :
    number (port (out (out (input z.re z.im (-z.im) z.re)))) =
      (⟨-6336,-5760⟩ : GaussianInt) * z := by
  rw [row]
  apply Zsqrtd.ext <;> dsimp [number] <;> ring

theorem agreesIffZero (z : GaussianInt) :
    number (port (out (out (input z.re z.im (-z.im) z.re)))) =
        (⟨-32,-96⟩ : GaussianInt)^2 * z ↔ z = 0 := by
  rw [encodedTwice]
  constructor
  · intro h
    by_contra hz
    have hgain := mul_right_cancel₀ hz h
    exact (by decide : (⟨-6336,-5760⟩ : GaussianInt) ≠ (⟨-32,-96⟩ : GaussianInt)^2) hgain
  · rintro rfl
    simp

end Seeker.Field137
