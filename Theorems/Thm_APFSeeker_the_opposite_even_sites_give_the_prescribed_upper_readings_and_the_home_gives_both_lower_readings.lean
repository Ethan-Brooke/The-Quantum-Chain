/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_opposite_even_sites_give_the_prescribed_upper_readings_and_the_home_gives_both_lower_readings
title: The three chosen sites give exactly the two requested Fourier samples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The three chosen sites give exactly the two requested Fourier samples. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AnExplicitThreeSiteFieldWithThePredictedSecondReading

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem opposite :
    ph mode plusSite = -(1/2) + (Real.sqrt 3:ℂ)/2*I ∧
    ph mode minusSite = -(1/2) - (Real.sqrt 3:ℂ)/2*I ∧
    tag plusSite = -1 ∧ tag minusSite = -1 := by
  have a : -(I * phaseAt mode plusSite) = (theta:ℂ)*I - 2*Real.pi*I := by
    norm_num [mode,theta,phaseAt,plusSite]
    ring
  have b : -(I * phaseAt mode minusSite) = 2*Real.pi*I - (theta:ℂ)*I := by
    norm_num [mode,theta,phaseAt,minusSite]
    ring
  have c : -(I * phaseAt (shifted 0) plusSite) = -(Real.pi*I) := by
    norm_num [shifted,phaseAt,plusSite]
    ring
  have d : -(I * phaseAt (shifted 0) minusSite) = Real.pi*I := by
    norm_num [shifted,phaseAt,minusSite]
    ring
  have r : Complex.exp (2*Real.pi*I) = 1 := by
    simp
  unfold tag ph
  rw [a,b,c,d,Complex.exp_sub,Complex.exp_neg,Complex.exp_pi_mul_I,
    show Complex.exp (2*Real.pi*I - (theta:ℂ)*I) =
      Complex.exp (2*Real.pi*I) * Complex.exp (-(theta:ℂ)*I) by rw [← Complex.exp_add]; congr 1; ring,
    r,div_one,one_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ← ofReal_cos,← ofReal_sin,trig.1,trig.2]
  push_cast
  simp only [inv_neg,inv_one,true_and,and_true]
  ring

theorem threeSites (a : Momentum) :
    reading a (sampleRow control) =
      (ph a plusSite * (-32*I) + ph a minusSite * (32*I),64-32*I) := by
  classical
  let s : Finset V3 := {site,plusSite,minusSite}
  have off (q : V3) (n : q ∉ s) : sampleRow control q = 0 := by
    simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at n
    simp [sampleRow,control,replaceGrid,displayField,display,n.1,n.2.1,n.2.2,toC]
  have home : ph a site = 1 := by simp [ph,phaseAt,site]
  unfold reading
  rw [tsum_eq_sum (s := s) (fun q n => by rw [off q n]; simp),
      tsum_eq_sum (s := s) (fun q n => by rw [off q n]; simp)]
  have h : site ≠ plusSite := by decide
  have j : site ≠ minusSite := by decide
  have k : plusSite ≠ minusSite := by decide
  simp [s,h,j,k,h.symm,j.symm,k.symm,home,sampleRow,control,replaceGrid,displayField,display,toC]
  ring

theorem shown :
    reading mode (sampleRow control) = (32*(Real.sqrt 3:ℂ),64-32*I) ∧
    reading (shifted mode) (sampleRow control) = (-32*(Real.sqrt 3:ℂ),64-32*I) := by
  obtain ⟨p,m,a,b⟩ := opposite
  rw [threeSites,threeSites,shift,shift,p,m,a,b]
  simp only [Prod.mk.injEq,and_true]
  constructor
  · linear_combination -32*(Real.sqrt 3:ℂ)*I_sq
  · linear_combination 32*(Real.sqrt 3:ℂ)*I_sq
end

end Seeker.Return215
