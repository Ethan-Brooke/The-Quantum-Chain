/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_full_gain_strictly_exceeds_the_isolated_station_contribution_at_every_step
title: Each uninterrupted gain has magnitude strictly greater than the twice-previous prediction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Each uninterrupted gain has magnitude strictly greater than the twice-previous prediction. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePreviousStationAndTheRestOfTheUncapturedWave

set_option autoImplicit false
namespace Seeker.Relay212
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem major (k : ℕ) :
    2 * Nat.choose (2*k+1) k < Nat.choose (2*(k+1)+1) (k+1) := by
  have sym := Nat.choose_symm (by omega : k ≤ 2*k+1)
  rw [show 2*k+1-k = k+1 by omega] at sym
  have eq : Nat.choose (2*k+1+1) (k+1) = 2 * Nat.choose (2*k+1) k := by
    rw [Nat.choose_succ_succ,sym]
    exact (two_mul _).symm
  rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,Nat.choose_succ_succ,eq]
  exact lt_add_of_pos_left _ (Nat.choose_pos (by omega))

theorem growth (k : ℕ) : 2 * magnitudeHalf k < magnitudeHalf (k+1) := by
  have a : k.choose (k/2) ≤ (k+1).choose ((k+1)/2) :=
    (Nat.choose_le_succ _ _).trans (Nat.choose_le_middle _ _)
  rw [magnitudeHalf,magnitudeHalf,← mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (major k) (Nat.choose_pos (by omega)))
    (Nat.mul_le_mul_left _ a)

theorem signedWeight (k : ℕ) : strength k = 2 * I^(k+1) * (magnitudeHalf k : ℂ) := by
  simp only [strength,magnitudeHalf,Nat.cast_mul,mul_assoc]

theorem unequal (k : ℕ) : strength (k+1) ≠ (2 * I) * strength k := by
  intro e
  rw [signedWeight,signedWeight,pow_succ I (k+1)] at e
  have h : (magnitudeHalf (k+1) : ℂ) = 2 * magnitudeHalf k := by
    apply mul_left_cancel₀ (show 2 * (I^(k+1)*I) ≠ 0 by
      exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ I_ne_zero) I_ne_zero))
    rw [e]
    ring
  have c : magnitudeHalf (k+1) = 2 * magnitudeHalf k := by exact_mod_cast h
  exact (growth k).ne c.symm
end

end Seeker.Relay212
