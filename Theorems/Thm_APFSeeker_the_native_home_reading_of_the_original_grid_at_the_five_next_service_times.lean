/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_native_home_reading_of_the_original_grid_at_the_five_next_service_times
title: Home gains for immediate and one-flight-delayed reuse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3 and 115, original APFOne task and service.
status: Original supplied world, two instrumented flight depths, original three-key histories.
statement: The two opposed channels of an original service have these common home gains at two through six flights. The finite calculation uses the original native symbol.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFiniteReachOfAFlightFromTheOriginalHome
import Theorems.Thm_APFSeeker_the_named_original_service_supplies_both_unique_local_choices_and_keeps_the_full_continuation_bill
import Theorems.Thm_APFSeeker_the_original_return_word_executes_at_each_clock_and_prices_every_continuation
import Theorems.Thm_APFSeeker_spatial_reflection_identifies_the_two_home_diagonals_of_every_original_flight_power

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

open Seeker.Offer115
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (laps101)

namespace Seeker.Reuse116

open Seeker.FlightSymbol (gain impulse)
open APFPaper6.TurnRule3 APFPaper6.MarkGrid

private theorem emptyTick (k : Fin 3) (f : V3 → Num4) (p : V3)
    (l : f (behind k p) = ⟨0,0,0,0⟩) (r : f (ahead k p) = ⟨0,0,0,0⟩) :
    tickField k f p = ⟨0,0,0,0⟩ := by
  unfold tickField
  rw [l,r]
  rfl

/-- The finite calculation discards only cells proved zero on the actual impulse. -/
theorem finiteReach (n : ℕ) (p : V3) (outside : ¬ inBox n p) :
    ((Seeker.FlightSymbol.advance^[n]) (impulse false)) p = ⟨0,0,0,0⟩ := by
  induction n generalizing p with
  | zero =>
    have off : p ≠ site := by
      intro e
      subst p
      exact outside (by decide)
    change onlyAt site _ p = _
    simp [onlyAt,off]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold Seeker.FlightSymbol.advance
    apply emptyTick <;> apply emptyTick <;> apply emptyTick <;> apply ih <;>
      simp only [inBox,ahead,behind] at outside ⊢ <;> omega

theorem clipCorrect (n : ℕ) :
    clipped n = (Seeker.FlightSymbol.advance^[n]) (impulse false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext p
    simp only [clipped,ih]
    split
    · rw [Function.iterate_succ_apply']
    · next h => exact (finiteReach _ _ h).symm

theorem sampleGain (n : ℕ) : gain n = sample n := by
  unfold sample
  rw [clipCorrect]
  rfl

theorem smallGains :
    gain 2 = (0,-4) ∧ gain 3 = (0,0) ∧ gain 4 = (4,0) ∧
    gain 5 = (0,0) ∧ gain 6 = (0,-32) := by
  simp only [sampleGain]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Seeker.Reuse116
