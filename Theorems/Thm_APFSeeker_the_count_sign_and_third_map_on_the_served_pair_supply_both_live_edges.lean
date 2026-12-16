/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_count_sign_and_third_map_on_the_served_pair_supply_both_live_edges
title: The actual signed third map on the served joint has two nonvanishing travelling edges
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The actual signed third map on the served joint has two nonvanishing travelling edges. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_free_second_tick_with_two_live_extremes_cannot_hide_a_missing_predecessor

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

open APFSib.MirrorNode Matrix

theorem asMatrix (c d : ℂ) (q : V3) (w : C2) :
    toVec (spin c d q w) =
      (c • (1 : M2) + (I * d * signAt q) • gZ) *ᵥ (toVec w) := by
  funext k
  fin_cases k <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,toVec,gZ,spin,add_comm]

theorem sib (μ : ℝ) (q : V3) :
    (signAt q : ℂ) = ((1 - I) * I ^ (height q) + (1 + I) * I ^ (-height q)) / 2 ∧
    ((Real.cos μ : ℂ) • (1 : M2) + (I * Real.sin μ * signAt q) • gZ) ∈ unitary M2 ∧
    ∀ w, toVec (spin (Real.cos μ) (Real.sin μ) q w) =
      ((Real.cos μ : ℂ) • (1 : M2) + (I * Real.sin μ * signAt q) • gZ) *ᵥ (toVec w) := by
  refine ⟨?_,the_mass_step_at_each_place_is_unitary μ (signAt q) ?_,asMatrix _ _ _⟩
  · rw [the_sign_by_the_count_is_the_hermitian_part_of_the_quarter_turn]
    unfold signAt; split <;> norm_num
  · unfold signAt; split <;> norm_num

theorem originValue :
    initial site site = ((0,-4 * I),(4 * I,0)) := by
  norm_num [initial,see,impulse,onlyAtJ,toC,origin]

theorem signHome : signAt site = 1 := by norm_num [signAt,site,height]

theorem homeMix (c d : ℂ) :
    mix c d initial site site = ((4*d,-4*I*c),(4*I*c,-4*d)) := by
  ext <;> simp [mix,originValue,spin,signHome] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem offHome (p q : V3) (ne : ¬ (p = site ∧ q = site)) :
    initial p q = 0 := by simp [initial,see,impulse,onlyAtJ,ne,zeroJ,toC]

theorem siteZero (c d : ℂ) (X : Wave) (p q : V3) (h : X p q = 0) :
    mix c d X p q = 0 := by simp [mix,spin,h]

theorem lone (X : Wave) (off : ∀ p q, ¬ (p = site ∧ q = site) → X p q = 0) :
    stays X ∧ high X site ∧ low X site := by
  exact ⟨fun p q n => off p q (fun h => n h.1),fun q _ n => off _ _ (fun h => n h.2),
    fun q _ n => off _ _ (fun h => n h.2)⟩

theorem mixture (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    stays (mix c d initial) ∧ high (mix c d initial) site ∧ both (mix c d initial) ∧
    (mix c d initial site site).1.1 ≠ 0 ∧ (mix c d initial site site).1.2 ≠ 0 ∧
    edges (mix c d initial) := by
  obtain ⟨a,b,z⟩ := lone _ (fun p q n => siteZero c d _ p q (offHome p q n))
  have l : (mix c d initial site site).1.1 ≠ 0 := by rw [homeMix]; simp [hd]
  have r : (mix c d initial site site).1.2 ≠ 0 := by rw [homeMix]; simp [hc]
  refine ⟨a,b,⟨⟨site,?_⟩,⟨site,?_⟩⟩,l,r,site,site,le_rfl,b,z,?_,?_⟩
  · intro e; exact l (congrArg Prod.fst e)
  · rw [homeMix]; simp [Prod.ext_iff,hd,hc]
  · intro e
    have h := congrArg Prod.fst e
    have g := congrArg Prod.snd e
    simp [upper,homeMix] at h g
    apply hc
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (I*h + g) / 8 + (c*I/2)*Complex.I_sq
  · intro e
    have h := congrArg Prod.fst e
    have g := congrArg Prod.snd e
    simp [lower,homeMix] at h g
    apply hc
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (g - I*h) / 8 + (c*I/2)*Complex.I_sq

end

end Seeker.Mirror209
