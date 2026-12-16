/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_the_two_native_mixtures_have_the_same_phase_and_equal_strength_as_the_mirror_numerator
title: Each of the two selected transfers is the equal weight mirror numerator times i, with no change of physical units
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Each of the two selected transfers is the equal weight mirror numerator times i, with no change of physical units. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_fourth_tick_cells_carry_the_full_signed_sum_in_the_native_field

set_option autoImplicit false
namespace Seeker.Relay211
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
noncomputable section

open Complex
open Seeker.Coupling (height)

theorem phases : signAt east = -1 ∧ signAt far = -1 := by
  norm_num [east,far,signAt,height]

theorem numerator (q : V3) (hq : signAt q = -1) (u : Num4) :
    toC (localMix u) = I • (spin 1 1 q (toC u)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [toC,localMix,spin,hq,smul_eq_mul] <;> ring

theorem normalized (q : V3) (hq : signAt q = -1) (u : Num4) :
    (Real.cos (Real.pi / 4) : ℂ) • toC (localMix u) =
        I • spin (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) q (toC u) := by
  rw [numerator q hq,Real.sin_pi_div_four,Real.cos_pi_div_four]
  apply Prod.ext <;> simp [spin,smul_eq_mul] <;> ring

theorem normFactor (u : Num4) :
    let v := localMix u
    v.r^2 + v.x^2 + v.y^2 + v.z^2 = 2 * (u.r^2 + u.x^2 + u.y^2 + u.z^2) := by
  simp only [localMix]
  ring

theorem atBoth (J : Joint2) :
    let u := seed J
    let D := fourth u site east
    let R := six u site far
    toC D.1 = I • spin 1 1 east (toC J.1) ∧
    toC D.2 = I • spin 1 1 east (toC J.2) ∧
    toC R.1 = I • spin 1 1 far (toC D.1) ∧
    toC R.2 = I • spin 1 1 far (toC D.2) := by
  dsimp only
  rw [eastFour,remote,← square]
  exact ⟨numerator _ phases.1 _,numerator _ phases.1 _,numerator _ phases.2 _,numerator _ phases.2 _⟩

theorem liveBoth :
    fourth impulse site east = (⟨0,-4,4,0⟩,⟨-4,0,0,4⟩) ∧
    six impulse site far = (⟨8,0,0,0⟩,⟨0,0,-8,0⟩) := by
  change fourth (seed origin) site east = _ ∧ six (seed origin) site far = _
  rw [eastFour,remote]
  decide
end

end Seeker.Relay211
