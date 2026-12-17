/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_two_nonzero_inputs_cancel_at_every_station_with_an_exact_ratio_to_the_live_entry
title: Opposite nonzero inputs at every station and their exact relation to the surviving amplitude
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Opposite nonzero inputs at every station and their exact relation to the surviving amplitude. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_central_binomial_excess_is_the_exact_nonzero_input_to_the_dark_component
import Theorems.Thm_APFSeeker_the_native_second_way_gives_the_opposite_row_at_each_successive_station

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

theorem inputSignal (k : ℕ) : (parts k).1 = signal k := by
  rw [inputA,eastFirst,mid,(adjacent k).2]
  by_cases h : k % 2 = 0 <;>
    simp [source,arm,h,selectRow,origin,toC,signal,delta] <;>
    ring_nf <;> simp
  ring

theorem opposite (k : ℕ) :
    (parts k).1 = signal k ∧ I*(parts k).2 = -signal k ∧ signal k ≠ 0 := by
  have h := merge k
  rw [dark,inputSignal] at h
  exact ⟨inputSignal k,eq_neg_of_add_eq_zero_right h.symm,signalLive k⟩

theorem strengthRatio (k : ℕ) :
    strength k = 2 * I * (2*(k:ℂ)+1) * delta k := by
  have s := Nat.choose_symm (by omega : k ≤ 2*k+1)
  rw [show 2*k+1-k = k+1 by omega,Nat.choose_succ_succ] at s
  have t : (Nat.choose (2*k+1) k : ℂ) = weightB k + weightA k := by
    unfold weightB weightA
    exact_mod_cast s.symm
  have a : weightB k + weightA k = (2*(k:ℂ)+1)*(weightB k-weightA k) := by
    linear_combination -2 * excess k
  unfold strength delta
  rw [t,a,pow_succ]
  ring

theorem calibrated (k : ℕ) :
    (2*(k:ℂ)+1) * signal k = -2 * strength k := by
  rw [strengthRatio,signal]
  ring
end

end Seeker.Relay212
