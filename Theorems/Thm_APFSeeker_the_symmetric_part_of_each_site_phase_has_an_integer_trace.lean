/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_symmetric_part_of_each_site_phase_has_an_integer_trace
title: The complementary sum of opposite site phases has integer coefficients
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The complementary sum of opposite site phases has integer coefficients. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheIntegerAndRootThreePartsOfAReadingAtOneMomentum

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

theorem traceAt (q : V3) :
    ∃ m : ℤ, ph mode q + conj (ph mode q) = (m:ℂ) := by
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
  · exact ⟨2,by norm_num [l]⟩
  · refine ⟨-1,?_⟩
    rw [l,Int.cast_one,one_mul,e]
    norm_num [map_ofNat]
    ring
  · refine ⟨-1,?_⟩
    rw [l,show ((2:ℤ):ℂ)*u = u+u by norm_num; ring,Complex.exp_add,e]
    norm_num [map_ofNat]
    have h3 : (Real.sqrt 3 : ℂ)^2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    linear_combination (Real.sqrt 3:ℂ)^2 / 2 * I_sq - h3 / 2

theorem traceSite (q : V3) (x y : ℤ) :
    integral ((ph mode q + conj (ph mode q)) * ((x:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨m,h⟩ := traceAt q
  refine ⟨m*x,m*y,?_⟩
  rw [h]
  push_cast
  ring
end

end Seeker.Return215
