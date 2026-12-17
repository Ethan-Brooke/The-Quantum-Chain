/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_any_nonzero_common_gain_requires_the_same_forbidden_relative_direction
title: Every nonzero common gain gives the same required relative direction after the first match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Every nonzero common gain gives the same required relative direction after the first match. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_required_upper_entries_are_opposite_and_the_free_upper_entries_at_the_next_cut_are_zero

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

theorem target (G : Packet) (g : ℂ) (hg : g ≠ 0)
    (f : test (actual true 2) G g) :
    let v := reading mode G
    let w := reading (shifted mode) G
    w.1 = -v.1 ∧ w.2 = v.2 ∧ (Real.sqrt 3:ℂ)*v.2 = (2-I)*v.1 ∧ v.1 ≠ 0 := by
  let m : ℂ := ((1:ℝ):ℂ) * ((Real.pi/4 : ℝ):ℂ)
  let a := g * Complex.cos m
  have l : Complex.cos m = Complex.sin m := by
    unfold m
    rw [Complex.ofReal_one,one_mul,← ofReal_sin,← ofReal_cos,
      Real.sin_pi_div_four,Real.cos_pi_div_four]
  have h : Complex.cos m ≠ 0 := by
    intro h
    have j : nativeGain * Complex.cos m = 2 := factors.1
    rw [h,mul_zero] at j
    norm_num at j
  have live : a ≠ 0 := mul_ne_zero hg h
  have k : g * (I * Complex.sin m) = a * I := by unfold a; rw [l]; ring
  have e : kC 1 (0,0,theta) = mode := (axis theta).1
  obtain ⟨p,q⟩ := halves _ _ _ _ _ _ _ _ _ e f
  simp only [id_eq] at p q
  rw [k] at p q
  let r : ℂ := Real.sqrt 3
  have hr : r ≠ 0 := by
    unfold r
    exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have d : readAt G mode 0 = 16*a*r ∧ readAt G (shifted mode) 0 = -(16*a*r) := by
    rw [p,q]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,topTransport.1,topTransport.2,
      topTwo.1,topTwo.2,mul_zero,zero_add,add_zero]
    unfold r
    constructor
    · linear_combination -16*a*(Real.sqrt 3:ℂ)*I_sq
    · linear_combination 16*a*(Real.sqrt 3:ℂ)*I_sq
  have b : readAt G mode 1 = 16*a*(2-I) ∧ readAt G (shifted mode) 1 = 16*a*(2-I) := by
    rw [p,q]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,transported.1,transported.2,atTwo.1,atTwo.2]
    change a * 32 + a*I*(-16) = _ ∧ a*I*(-16) + a * 32 = _
    constructor <;> ring
  change readAt G (shifted mode) 0 = -readAt G mode 0 ∧
    readAt G (shifted mode) 1 = readAt G mode 1 ∧
    r * readAt G mode 1 = (2-I) * readAt G mode 0 ∧ readAt G mode 0 ≠ 0
  rw [d.1,d.2,b.1,b.2]
  exact ⟨rfl,rfl,by ring,mul_ne_zero (mul_ne_zero (by norm_num) live) hr⟩
end

end Seeker.Return215
