/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_three_central_coefficients_alternate_without_ever_losing_the_live_value
title: The central and adjacent Pascal coefficients and the equal transverse counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The central and adjacent Pascal coefficients and the equal transverse counts. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_pair_of_transverse_moves_reduces_to_two_shifts_with_a_common_phase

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

theorem diagonal (k : ℕ) (u : ℂ) :
    pos^[k] (neg^[k] (point u)) = center k u := by
  exact (congrFun (commute.comp_iterate k) (point u)).symm

theorem mid (k : ℕ) :
    countLine k 0 = if k % 2 = 0 then (k.choose (k/2) : ℂ) else 0 := by
  split
  · have h := scalarCount (k/2) (k/2)
    rw [show k/2 + k/2 = k by omega,sub_self] at h
    exact h
  · exact parityCount _ _ (by omega)

theorem adjacent (k : ℕ) :
    countLine k (-1) = (if k % 2 = 0 then 0 else (k.choose (k/2) : ℂ)) ∧
    countLine k 1 = (if k % 2 = 0 then 0 else (k.choose (k/2) : ℂ)) := by
  by_cases h : k % 2 = 0
  · rw [if_pos h]
    exact ⟨parityCount _ _ (by omega),parityCount _ _ (by omega)⟩
  rw [if_neg h]
  have a := scalarCount (k/2) (k-k/2)
  have b := scalarCount (k-k/2) (k/2)
  rw [show k/2 + (k-k/2) = k by omega,show (↑(k/2:ℕ):ℤ) - ↑(k-k/2:ℕ) = -1 by omega] at a
  rw [show k-k/2 + k/2 = k by omega,show (↑(k-k/2:ℕ):ℤ) - ↑(k/2:ℕ) = 1 by omega,
    Nat.choose_symm (by omega : k/2 ≤ k)] at b
  exact ⟨a,b⟩

theorem south (k : ℕ) (u : ℂ) : march pos neg (point u) (2*k+1) (-1) =
    Nat.choose (2*k+1) k • neg (center k u) := by
  have h := pascal pos neg (point u) commute k (k+1)
  rw [show k+(k+1) = 2*k+1 by omega,show (k:ℤ) - ↑(k+1:ℕ) = -1 by omega,
    Function.iterate_succ_apply' neg,(commute.iterate_left k) (neg^[k] (point u)),diagonal] at h
  exact h

theorem north (k : ℕ) (u : ℂ) : march pos neg (point u) (2*k+1) 1 =
    Nat.choose (2*k+1) k • pos (center k u) := by
  have h := pascal pos neg (point u) commute (k+1) k
  rw [show k+1+k = 2*k+1 by omega,show (↑(k+1:ℕ):ℤ) - k = 1 by omega,
    Function.iterate_succ_apply' pos,diagonal] at h
  have sym := Nat.choose_symm (by omega : k ≤ 2*k+1)
  rw [show 2*k+1-k = k+1 by omega] at sym
  rw [sym] at h
  exact h
end

end Seeker.Relay212
