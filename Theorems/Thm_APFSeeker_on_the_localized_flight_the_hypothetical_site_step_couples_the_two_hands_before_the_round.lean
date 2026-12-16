/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_on_the_localized_flight_the_hypothetical_site_step_couples_the_two_hands_before_the_round
title: Both hands and the shared site coefficient in the physical clock order on any occupied stripe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: Both hands and the shared site coefficient in the physical clock order on any occupied stripe. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_fourier_values_of_each_reached_row_are_the_walk_and_its_opposite_hand
import Theorems.Thm_APFSeeker_the_site_turn_transfers_each_mirror_reading_into_the_other_with_the_exact_alternating_phase

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem afterSite (a : Momentum) (u : Bool) (n : ℕ) (c d : ℂ) :
    let F := actual u n
    let v := reading a F
    let w := reading (shifted a) F
    toVec (reading a (cRound (turnAt c d F))) =
      factor • (roundM a *ᵥ toVec (couple c d (parityUnit n) v w)) ∧
    toVec (reading (shifted a) (cRound (turnAt c d F))) =
      factor • (roundM (reflected a) *ᵥ toVec (couple c d (otherUnit n) w v)) := by
  obtain ⟨h,l⟩ := actualSpace u n
  have e := paired a _ h n l c d
  have s : roundM (shifted a) = roundM (reflected a) :=
    the_round_a_quarter_turn_on_in_every_axis_is_the_round_with_the_third_momentum_reversed _ _ _
  dsimp only
  rw [roundLaw _ _ (finiteTurn _ _ _ h),roundLaw _ _ (finiteTurn _ _ _ h),e.1,e.2,byMatrix,byMatrix,s]
  exact ⟨rfl,rfl⟩

theorem thirdOnly (A : M2) :
    (A * gX = -(gX * A) ∧ A * gY = -(gY * A) ∧ A * gZ = gZ * A) ↔
    ∃ m : ℂ, A = m • gZ :=
  the_coupling_map_is_a_number_times_the_third_map A

theorem siteIsSib (μ : ℝ) (F : Packet) (p : V3) :
    let siteMatrix := (Real.cos μ : ℂ) • (1 : M2) + (I * Real.sin μ * signAt p) • gZ
    siteMatrix ∈ unitary M2 ∧
      toVec (turnAt (Real.cos μ) (Real.sin μ) F p) = siteMatrix *ᵥ toVec (F p) :=
  ⟨(Mirror209.sib μ p).2.1,(Mirror209.sib μ p).2.2 _⟩
end

end Seeker.Hands213
