/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_with_the_full_original_task_and_bill_each_pair_of_native_flights_misses_at_least_one_moving_reading
title: Both ordinary flights execute in sequence with the original full service and three addresses but no fixed nonzero mixing fits both at a moving third mode
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Both ordinary flights execute in sequence with the original full service and three addresses but no fixed nonzero mixing fits both at a moving third mode. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_served_receiver_matches_a_nonparallel_moving_pair_for_one_flight_and_separates_it_on_the_next
import Theorems.Thm_APFSeeker_no_nonzero_mixing_angle_or_fixed_gain_can_make_a_moving_third_mode_fit_two_ordinary_rounds

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem twoFlights (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront n) (endpoint n) ∧
    Complete C hr b (nextFront (n+1)) (endpoint (n+1)) ∧
    Complete C hr b (nextFront (n+2)) (endpoint (n+2)) ∧
    Executes step Seeker.Lineage091.nextSix91 (endpoint n) (endpoint (n+2)) ∧
    (∀ (u : Bool) (k μ s : ℝ), Real.sin (s*k) ≠ 0 → Real.sin (s*μ) ≠ 0 →
      ∀ (g : ℂ), g ≠ 0 →
      ¬ (fits (actual u n) (actual u (n+1)) id id g μ s (0,0,k) ∧
         fits (actual u (n+1)) (actual u (n+2)) id id g μ s (0,0,k))) := by
  obtain ⟨i,j,p,q,r,_,_,_⟩ := named C hc hr b n
  obtain ⟨_,_,_,f,h,_,_,_⟩ := named C hc hr b (n+1)
  exact ⟨i,j,p,q,f,(executes_append step _ _ _ _).mpr ⟨_,r,h⟩,fun u => movingLimit u n⟩
end

end Seeker.Scope214
