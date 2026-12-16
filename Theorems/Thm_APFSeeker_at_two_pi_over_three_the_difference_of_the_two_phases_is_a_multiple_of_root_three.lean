/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_at_two_pi_over_three_the_difference_of_the_two_phases_is_a_multiple_of_root_three
title: At the chosen moving mode the imaginary difference of each site phase belongs to the root three lattice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: At the chosen moving mode the imaginary difference of each site phase belongs to the root three lattice. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePositionSignAndTwoReadingsAtTheThirdRootOfUnity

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

theorem trig : Real.sin theta = Real.sqrt 3 / 2 ∧ Real.cos theta = -(1/2) := by
  rw [show theta = Real.pi - Real.pi/3 by unfold theta; ring,
    Real.sin_sub,Real.cos_sub,Real.sin_pi,Real.cos_pi,Real.sin_pi_div_three,Real.cos_pi_div_three]
  constructor <;> ring

theorem wind (q : V3) :
    ∃ m : ℤ, ph mode q - conj (ph mode q) = (Real.sqrt 3 : ℂ) * (m:ℂ) * I := by
  let u : ℂ := (theta:ℂ)*I
  have e : Complex.exp u = (-(1/2) : ℂ) + (Real.sqrt 3:ℂ)/2*I := by
    rw [show u = (theta:ℂ)*I from rfl,Complex.exp_mul_I,← ofReal_sin,← ofReal_cos,trig.1,trig.2]
    norm_num
  have a : ph mode q = Complex.exp (((-q.z)%3 : ℤ) * u) := by
    have b : -(I * phaseAt mode q) =
        (((-q.z)%3 : ℤ):ℂ) * u + (((-q.z)/3 : ℤ):ℂ) * (2 * Real.pi * I) := by
      have f : (((-q.z)%3 : ℤ):ℂ) + 3*(((-q.z)/3 : ℤ):ℂ) = -(q.z:ℂ) := by
        exact_mod_cast Int.emod_add_mul_ediv (-q.z) 3
      simp [phaseAt,mode,u,theta]
      linear_combination (-2 * (Real.pi:ℂ)*I/3) * f
    rw [ph,b,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [a]
  have l : (-q.z)%3 = 0 ∨ (-q.z)%3 = 1 ∨ (-q.z)%3 = 2 := by omega
  rcases l with l|l|l
  · exact ⟨0,by simp [l]⟩
  · refine ⟨1,?_⟩
    rw [l,Int.cast_one,one_mul,e]
    norm_num [map_ofNat]
    ring
  · refine ⟨-1,?_⟩
    rw [l,show ((2:ℤ):ℂ)*u = u+u by norm_num; ring,Complex.exp_add,e]
    norm_num [map_ofNat]
    ring

theorem siteGap (q : V3) (x y : ℤ) :
    gap ((ph mode q - conj (ph mode q)) * ((x:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨m,h⟩ := wind q
  refine ⟨-m*y,m*x,?_⟩
  rw [h]
  push_cast
  linear_combination (Real.sqrt 3:ℂ)*m*y*I_sq
end

end Seeker.Return215
