/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_every_even_depth_has_an_exact_nonzero_transport_with_alternating_exchange
title: The exact gain and the alternating exchange law on the moving axis for every positive even depth
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The exact gain and the alternating exchange law on the moving axis for every positive even depth. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_central_coefficients_alternate_without_ever_losing_the_live_value
import Theorems.Thm_APFSeeker_the_leading_plane_is_the_actual_second_way_of_the_uncaptured_service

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

theorem collapse (a b d e : ℂ) :
    I * (d * (a + I * b)) + e * (a + I * b) +
    (d * (I * a + b) + I * (e * (I * a + b))) = 2 * I * (d*a + e*b) := by
  ring_nf
  rw [I_sq]
  ring

theorem value (v : C2) (k : ℕ) (x p q : ℤ) (hp : x-1 = 2*p) (hq : x+1 = 2*q) :
    sheet v (2*k+1) 0 x = (Nat.choose (2*k+1) k : ℂ) *
      (2*I*((I^k * countLine k p)*v.1 + (I^k * countLine k q)*v.2)) := by
  unfold sheet
  rw [zero_sub,zero_add,south,north]
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,neg,pos,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,hp,hq,central]
  rw [← mul_add,collapse]

theorem leadingPair (v : C2) (k : ℕ) :
    wave v (index k) (tip (index k)) = strength k • axis k v := by
  change wave v ((2*k+1)+1) ⟨0,0,↑((2*k+1)+1:ℕ)⟩ = _
  rw [leading,zero_sub,zero_add,value _ _ _ (-1) 0 (by decide) (by decide),
      value _ _ _ 0 1 (by decide) (by decide),mid,(adjacent k).1,(adjacent k).2]
  by_cases h : k % 2 = 0 <;>
    apply Prod.ext <;> simp [strength,axis,h,pow_succ,smul_eq_mul] <;> ring

theorem nonzero (k : ℕ) : strength k ≠ 0 := by
  have s : (Nat.choose (2*k+1) k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2*k+1)).ne'
  have t : (k.choose (k/2) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k/2 ≤ k)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ I_ne_zero)) s) t

theorem across (J : Joint2) (k : ℕ) :
    see ((fly^[index k]) (seed J)) site (tip (index k)) =
      (strength k • axis k (toC J.1),strength k • axis k (toC J.2)) := by
  rw [bothRows,leadingPair,leadingPair]

theorem live (k : ℕ) :
    let F := (room101 (index k) served).1.2
    let r := F site (tip (index k))
    (toC r.1,toC r.2) =
      (strength k • axis k (toC origin.1),strength k • axis k (toC origin.2)) ∧ r ≠ zeroJ := by
  intro F r
  have e : see F site (tip (index k)) =
      (strength k • axis k (toC origin.1),strength k • axis k (toC origin.2)) := by
    unfold F
    rw [reached,leadingPair,leadingPair]
  refine ⟨e,fun h => ?_⟩
  have a := (zeroRead r).mpr h
  change see F site (tip (index k)) = _ at a
  rw [e] at a
  have z := congrArg Prod.fst a
  by_cases b : k % 2 = 0 <;>
    simp [axis,b,toC,origin,smul_eq_mul,nonzero] at z
end

end Seeker.Relay212
