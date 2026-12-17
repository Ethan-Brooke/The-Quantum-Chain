/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_physical_two_nodes_force_zero_exchange_on_any_unbroken_flight_even_after_a_delay
title: The actual rest mode rules out a nonzero site contribution before or after the free round even allowing any later cut and any common gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The actual rest mode rules out a nonzero site contribution before or after the free round even allowing any later cut and any common gain. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_rest_nodes_carry_the_same_full_nonzero_row_at_every_round
import Theorems.Thm_APFSeeker_on_the_localized_flight_the_hypothetical_site_step_couples_the_two_hands_before_the_round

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

theorem phaseLive (j : ℕ) : parityUnit j ≠ 0 := by
  unfold parityUnit
  split <;> simp

theorem rigid (v : C2) (h : v ≠ 0) (axis0 : v.1 = 0 ∨ v.2 = 0)
    (c d z a : ℂ) (hz : z ≠ 0)
    (e : couple c d z v v = a • v) :
    d = 0 ∧ c = a := by
  have off : d = 0 := by
    rcases axis0 with f|f
    · have l : v.2 ≠ 0 := fun h₂ => h (Prod.ext f h₂)
      have q := congrArg Prod.fst e
      simpa [couple,f,l,hz] using q
    · have l : v.1 ≠ 0 := fun h₁ => h (Prod.ext h₁ f)
      have q := congrArg Prod.snd e
      simpa [couple,f,l,hz] using q
  refine ⟨off,?_⟩
  have eq : (c-a) • v = 0 := by
    rw [sub_smul,sub_eq_zero]
    rw [← e,off]
    apply Prod.ext <;> simp [couple]
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right h)

theorem rigidRest (u : Bool) (n : ℕ) (c d a : ℂ)
    (h : reading 0 (turnAt c d (actual u n)) = a • reading 0 (actual u n)) :
    d = 0 ∧ c = a := by
  obtain ⟨f,e⟩ := actualSpace u n
  obtain ⟨eq,l,_,z⟩ := basisReading u n
  rw [(paired 0 _ f n e c d).1,← eq] at h
  refine rigid _ l ?_ _ _ _ _ (phaseLive _) h
  split at z
  · exact Or.inl z.1
  · exact Or.inr z.1

theorem aligned (u : Bool) (m n : ℕ) (b : ℂ) :
    b • reading 0 (actual u m) =
    (b * factor^m * (factor^n)⁻¹) • reading 0 (actual u n) := by
  rw [(twoRest _ _).1,(twoRest _ _).1,smul_smul,smul_smul,mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ gainLive),mul_one]

theorem excludesDelay (u : Bool) (n m : ℕ) (c d b : ℂ) (hd : d ≠ 0) :
    let target := b • reading 0 (actual u m)
    reading 0 (turnAt c d (actual u n)) ≠ target ∧
    reading 0 (cRound (turnAt c d (actual u n))) ≠ target ∧
    reading 0 (turnAt c d (cRound (actual u n))) ≠ target := by
  have aux (j : ℕ) (r : ℂ) :
      reading 0 (turnAt c d (actual u j)) ≠ r • reading 0 (actual u m) := by
    rw [aligned u m j r]
    exact fun h => hd (rigidRest _ _ _ _ _ h).1
  refine ⟨aux _ _,?_,by rw [← actualStep]; exact aux _ _⟩
  have e : reading 0 (cRound (turnAt c d (actual u n))) =
      factor • reading 0 (turnAt c d (actual u n)) := by
    rw [roundLaw _ _ (finiteTurn _ _ _ (actualSpace u n).1)]
    exact the_symbol_at_no_momentum_is_the_eighth_turn _
  rw [e]
  intro g
  apply aux n (factor⁻¹ * b)
  rw [mul_smul,← g,inv_smul_smul₀ gainLive]

theorem freeIff (u : Bool) (n : ℕ) (c d : ℂ) :
    reading 0 (cRound (turnAt c d (actual u n))) = reading 0 (actual u (n+1)) ↔
      c = 1 ∧ d = 0 := by
  constructor
  · intro e
    rw [actualStep,roundLaw _ _ (finiteTurn _ _ _ (actualSpace u n).1),
      roundLaw _ _ (actualSpace u n).1] at e
    have r (v : C2) : symb 0 v = factor • v :=
      the_symbol_at_no_momentum_is_the_eighth_turn v
    rw [r,r] at e
    have t := rigidRest u n c d 1 (by rw [one_smul]; exact smul_right_injective _ gainLive e)
    exact t.symm
  · rintro ⟨rfl,rfl⟩
    have e : turnAt 1 0 (actual u n) = actual u n := by
      funext p
      simp [turnAt,spin]
    rw [e,actualStep]
end

end Seeker.Hands213
