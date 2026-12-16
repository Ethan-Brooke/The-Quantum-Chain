/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_served_receiver_matches_a_nonparallel_moving_pair_for_one_flight_and_separates_it_on_the_next
title: The served receiver reproduces the selected moving pair once and separates it on the next ordinary flight with all three original addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: The served receiver reproduces the selected moving pair once and separates it on the next ordinary flight with all three original addresses. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_free_round_meets_the_equal_hand_rest_reading_but_no_word_meets_the_three_momentum_Dirac_test
import Theorems.Thm_APFSeeker_at_each_positive_depth_a_moving_mode_with_distinct_hand_directions_matches_the_coupled_output
import Theorems.Thm_APFSeeker_away_from_zero_sine_no_two_successive_native_flights_match_the_same_coupled_third_momentum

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

theorem consecutive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : ℕ) (hn : 1 ≤ n) :
    let t := 2*Real.pi / (2*(n:ℝ)+1)
    let a : Momentum := (0,0,(t:ℂ))
    let v := reading a (actual true n)
    let w := reading (shifted a) (actual true n)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront n) (endpoint n) ∧
    Complete C hr b (nextFront (n+1)) (endpoint (n+1)) ∧
    Complete C hr b (nextFront (n+2)) (endpoint (n+2)) ∧
    Executes step Seeker.Lineage091.flightWord91 (endpoint n) (endpoint (n+1)) ∧
    Executes step Seeker.Lineage091.flightWord91 (endpoint (n+1)) (endpoint (n+2)) ∧
    v.1*w.2 - v.2*w.1 ≠ 0 ∧
    fits (actual true n) (actual true (n+1)) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,t) ∧
    ¬ fits (actual true (n+1)) (actual true (n+2)) id id (2 * Real.sqrt 2 : ℝ)
      (Real.pi/4) 1 (0,0,t) := by
  let t := 2*Real.pi / (2*(n:ℝ)+1)
  have eq : (2*(n:ℝ)+1)*t = 2*Real.pi := by unfold t; field_simp
  have lo : 0 < t := by unfold t; positivity
  have hi : t < Real.pi := by
    have r : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)).mpr
    linarith [mul_le_mul_of_nonneg_right r Real.pi_pos.le,Real.pi_pos]
  obtain ⟨apartHere,matchHere⟩ := moving n t eq lo hi
  have h : Complex.sin (t:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi lo hi).ne'
  obtain ⟨i,j,k,l,m,_,_,_⟩ := named C hc hr b n
  obtain ⟨_,_,_,q,r,_,_,_⟩ := named C hc hr b (n+1)
  exact ⟨i,j,k,l,q,m,r,apartHere,matchHere,noRepeat true n t h matchHere⟩
end

end Seeker.Scope214
