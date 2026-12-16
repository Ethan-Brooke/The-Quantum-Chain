/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_central_binomial_excess_is_the_exact_nonzero_input_to_the_dark_component
title: The surviving part of the central row is nonzero and quantified by the difference of adjacent binomial coefficients
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The surviving part of the central row is nonzero and quantified by the difference of adjacent binomial coefficients. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_even_depth_has_an_exact_nonzero_transport_with_alternating_exchange
import Definitions.Def_APFSeeker_TheMovingInterventionAndTwoFixedReadingsAtEachDepth

set_option autoImplicit false
namespace Seeker.Relay212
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
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem excess (k : ℕ) :
    (weightB k - weightA k) * ((k:ℂ)+1) = weightB k := by
  have a := Nat.add_one_mul_choose_eq (2*k) k
  rw [Nat.choose_succ_succ] at a
  have b : ((2:ℂ)*k+1) * weightB k = (weightB k + weightA k) * ((k:ℂ)+1) := by
    unfold weightA weightB
    exact_mod_cast a
  linear_combination b

theorem signalLive (k : ℕ) : signal k ≠ 0 := by
  have p : weightB k ≠ 0 := by
    unfold weightB
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2*k)).ne'
  have a : weightB k - weightA k ≠ 0 := by
    intro e
    apply p
    rw [← excess k,e,zero_mul]
  have b : (k.choose (k/2) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k/2 ≤ k)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a (pow_ne_zero _ I_ne_zero)) b)
    (mul_ne_zero (by norm_num) I_ne_zero)

theorem fringe (k : ℕ) (u : ℂ) :
    pos (march pos neg (point u) (2*k) (-2)) = Nat.choose (2*k) (k+1) • neg (center k u) := by
  cases k with
  | zero => simp [march]
  | succ j =>
    have h := pascal pos neg (point u) commute j (j+2)
    rw [show j+(j+2) = 2*(j+1) by omega,show (j:ℤ)-↑(j+2:ℕ) = -2 by omega] at h
    have sym := Nat.choose_symm (by omega : j ≤ 2*(j+1))
    rw [show 2*(j+1)-j = j+2 by omega] at sym
    rw [h,map_nsmul,← sym]
    rw [← Function.iterate_succ_apply' pos]
    rw [Function.iterate_succ_apply' neg,(commute.iterate_left (j+1)) (neg^[j+1] (point u)),diagonal]

theorem eastFirst (v : C2) (k : ℕ) :
    pos (sheet v (2*k) (-1)) 1 =
    weightA k * (I * (I^k * countLine k 0 * (v.1 + I*v.2)) +
      I^k * countLine k 1 * (v.1 + I*v.2)) +
    weightB k * ((I^k * countLine k 0 * (I*v.1 + v.2)) +
      I * (I^k * countLine k 1 * (I*v.1 + v.2))) := by
  have h (u : ℂ) : march pos neg (point u) (2*k) 0 = Nat.choose (2*k) k • center k u := by
    have a := pascal pos neg (point u) commute k k
    rw [show k+k = 2*k by omega,sub_self,diagonal] at a
    exact a
  unfold sheet
  rw [map_add,show (-1:ℤ)-1 = -2 by decide,show (-1:ℤ)+1 = 0 by decide,fringe,h,map_nsmul]
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,neg,pos,AddMonoidHom.coe_mk,ZeroHom.coe_mk,weightA,weightB,
    show (1:ℤ)-1 = 2*0 by decide,show (1:ℤ)+1 = 2*1 by decide,central]
end

end Seeker.Relay212
