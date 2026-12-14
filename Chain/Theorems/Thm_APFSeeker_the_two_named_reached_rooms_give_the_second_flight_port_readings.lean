/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_two_named_reached_rooms_give_the_second_flight_port_readings
title: Two successive native flights on the original prepared rooms give both fixed-port controls
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Seeker 134 original prepared receiver, turned and unturned; Paper 24 Supplement v1.5, cross-branch matrix element.
statement: Quote the exact second-flight port at the native unturned and turned endpoints. Compare the two measured ports with the numerical predictions from squaring the one-flight gain.
-/
import Theorems.Thm_APFSeeker_the_fixed_port_after_two_uninterrupted_flights_has_a_different_gain
import Theorems.Thm_APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing

set_option autoImplicit false
open APFOne APFOne.TurnWriter
open Seeker.Field134 (port)
open Seeker.NativeFlight134 (endRoom number)
open Seeker.Match128 (finished)
open Seeker.Pair083 (named83)
namespace Seeker.Field137

theorem measured :
    port (endRoom (endRoom (finished false named83))).1.2 = (-96768,4608) := by
  rw [PhaseTest134.reachedField,PhaseTest134.reachedField,PhaseTest134.originalInput,row]
  decide

theorem turned :
    port (endRoom (endRoom (act knock (finished false named83)))).1.2 = (-4608,-96768) := by
  rw [PhaseTest134.reachedField,PhaseTest134.reachedField,PhaseTest134.turnedInput,row]
  decide

theorem predicted :
    (⟨-32,-96⟩ : GaussianInt)^2 * ⟨8,-8⟩ = ⟨-16384,114688⟩ ∧
    (⟨-32,-96⟩ : GaussianInt)^2 * ⟨8,8⟩ = ⟨-114688,-16384⟩ := by decide

end Seeker.Field137
