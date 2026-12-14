/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_two_actual_knocks_determine_any_additive_map_agreeing_on_both_responses
title: Two actual knocks determine any matching additive endomorphism
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Original B06 serving trial, Seeker 132, and Paper 24 Supplement v1.5.
statement: An additive Gaussian endomorphism agreeing on both selected native transitions is multiplication by i.
-/
import Definitions.Def_APFSeeker_TheIntegerReadingOfAnOriginalReceiverRing
import Theorems.Thm_APFSeeker_a_nonzero_input_and_its_quarter_turn_determine_any_additive_gaussian_response

set_option autoImplicit false

open APFPaper5.K1.SideAndRing (held)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89)
open Seeker.Contact (Memory)
open Seeker.Knock132 (afterMem)

namespace Seeker.TurnReading133

private theorem rawAfterKnock (k : Fin 2) (m : Memory) (h : held (context89 m k)) :
    raw k (afterMem k m) = (⟨0,1⟩ : GaussianInt) * raw k m := by
  apply GaussianInt.toComplex_inj.mp
  have hi : ((⟨0,1⟩ : GaussianInt) : ℂ) = Complex.I := by
    rw [GaussianInt.toComplex_def']; simp
  rw [GaussianInt.toComplex_mul, hi]
  exact (Knock132.coordinates k m h).1

/-- A supplied additive endomorphism matching both actual selected-ring
transitions must be the quarter-turn multiplier everywhere on the Gaussian
lattice. No price is assigned to evaluating that map on arbitrary numbers. -/
theorem twoNativeKnocksDetermineAdditiveMap (k : Fin 2) (m : Memory)
    (h : ∀ j, held (context89 m j)) (f : GaussianInt →+ GaussianInt)
    (h₀ : f (raw k m) = raw k (afterMem k m))
    (h₁ : f (raw k (afterMem k m)) = raw k (afterMem k (afterMem k m))) :
    f = AddMonoidHom.mulLeft (⟨0, 1⟩ : GaussianInt) := by
  have nonzero : raw k m ≠ 0 := by
    intro eq
    exact Knock132.number_ne_zero k m (GaussianInt.toComplex_eq_zero.mpr eq)
  have first := rawAfterKnock k m (h k)
  have second := rawAfterKnock k (afterMem k m) (Knock132.heldAfter k m h k)
  apply multiplierDeterminedByTwoInputs _ (raw k m) _ nonzero (h₀.trans first)
  simpa only [← first] using h₁.trans second


end Seeker.TurnReading133
