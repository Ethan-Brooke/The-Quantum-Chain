/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_three_momenta_rule_out_the_master_Dirac_reading_on_one_localized_field
title: The three overlapping momentum samples of the original field rule out the exact Dirac outputs in this fixed registration
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: The three overlapping momentum samples of the original field rule out the exact Dirac outputs in this fixed registration. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_four_quarter_samples_of_the_actual_flight_alternate_in_two_pairs
import Theorems.Thm_APFSeeker_one_output_cannot_repeat_and_separate_the_same_pair_of_momentum_readings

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

theorem threeTests (u : Bool) (n : ℕ) (G : Packet) (source dest : Hand → Hand)
    (hi : Function.Injective source) (ho : Function.Injective dest)
    (gain : ℂ) (hg : gain ≠ 0) (μ s : ℝ) (hs : s ≠ 0) (hc : Real.cos (s*μ) ≠ 0) :
    ¬ (fits (actual u n) G source dest gain μ s (sample s 0) ∧
       fits (actual u n) G source dest gain μ s (sample s 1) ∧
       fits (actual u n) G source dest gain μ s (sample s 2)) := by
  rintro ⟨a,b,d⟩
  obtain ⟨s0,s1,s2⟩ := samples s hs
  have p := (halves _ _ _ _ _ _ _ _ _ s0 a).2
  obtain ⟨q,r⟩ := halves _ _ _ _ _ _ _ _ _ s1 b
  have t := (halves _ _ _ _ _ _ _ _ _ s2 d).1
  obtain ⟨live,same,other,pair⟩ := four u n
  have nz : Complex.cos ((s:ℂ) * μ) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_cos]
    exact_mod_cast hc
  rw [backNodes.1,one_mulVec,show shifted 0 = oneNode from rfl,same] at p
  rw [forwardNodes.2.1,one_mulVec,same] at q
  rw [backNodes.2,one_mulVec,same] at r
  rw [forwardNodes.2.2.1,neg_mulVec,one_mulVec,show shifted twoNode = threeNode from rfl,other] at t
  exact conflict _ _ _ _ _ _ _ _ (mul_ne_zero hg nz) live pair hi ho q t p r

theorem noGlobal (u : Bool) (n : ℕ) (G : Packet) (source dest : Hand → Hand)
    (hi : Function.Injective source) (ho : Function.Injective dest)
    (gain : ℂ) (hg : gain ≠ 0) (μ s : ℝ) (hs : s ≠ 0) (hc : Real.cos (s*μ) ≠ 0) :
    ¬ ∀ p, fits (actual u n) G source dest gain μ s p := by
  intro h
  exact threeTests u n G source dest hi ho gain hg μ s hs hc ⟨h _,h _,h _⟩
end

end Seeker.Scope214
