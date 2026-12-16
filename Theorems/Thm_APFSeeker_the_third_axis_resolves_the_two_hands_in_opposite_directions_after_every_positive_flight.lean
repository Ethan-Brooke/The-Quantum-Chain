/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_third_axis_resolves_the_two_hands_in_opposite_directions_after_every_positive_flight
title: The moving field gives opposite third-axis rotations and a nonzero determinant at an explicit real momentum for each positive round count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The moving field gives opposite third-axis rotations and a nonzero determinant at an explicit real momentum for each positive round count. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_rest_nodes_carry_the_same_full_nonzero_row_at_every_round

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

theorem alongThird (t : ℂ) (n : ℕ) :
    let a : Momentum := (0,0,t)
    let v := reading a (actual true n)
    let w := reading (shifted a) (actual true n)
    let z := factor^n * (-4*I)
    v = (-I * Complex.sin (n*t) * z, Complex.cos (n*t) * z) ∧
    w = (I * Complex.sin (n*t) * z, Complex.cos (n*t) * z) := by
  induction n with
  | zero =>
    simp [readLaunch,loadRow,selectRow,toC,origin]
  | succ n ih =>
    obtain ⟨h,g⟩ := ih
    obtain ⟨e,f⟩ := bothHands (0,0,t) true n
    rw [h] at e
    rw [g] at f
    have z (s : ℂ) : roundM (0,0,s) = stepM s gZ := by
      simp [roundM,a_step_at_no_momentum_is_one]
    dsimp only [reflected] at f
    rw [z] at e f
    constructor
    · apply vecInject
      refine e.trans ?_
      funext j
      fin_cases j <;>
        simp [toVec,stepM,gZ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply,
          Nat.cast_add,add_mul,Complex.sin_add,Complex.cos_add,pow_succ] <;>
        ring_nf
      simp only [I_three]
      ring
    · apply vecInject
      refine f.trans ?_
      funext j
      fin_cases j <;>
        simp [toVec,stepM,gZ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply,
          Nat.cast_add,add_mul,Complex.sin_add,Complex.cos_add,pow_succ] <;>
        ring_nf
      simp only [I_three]
      ring

theorem apart (n : ℕ) (hn : n ≠ 0) :
    let a : Momentum := (0,0,(Real.pi : ℂ)/(4*n))
    let v := reading a (actual true n)
    let w := reading (shifted a) (actual true n)
    v.1*w.2 - v.2*w.1 ≠ 0 := by
  let t := (Real.pi : ℂ)/(4*n)
  have h : (2:ℂ)*(n*t) = (Real.pi : ℂ)/2 := by
    have p : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    unfold t
    field_simp
    ring
  have d : 2 * Complex.sin (n*t) * Complex.cos (n*t) = 1 := by
    rw [← Complex.sin_two_mul,h,Complex.sin_pi_div_two]
  obtain ⟨e,f⟩ := alongThird t n
  change (reading (0,0,t) (actual true n)).1 * (reading (shifted (0,0,t)) (actual true n)).2 -
    (reading (0,0,t) (actual true n)).2 * (reading (shifted (0,0,t)) (actual true n)).1 ≠ 0
  rw [e,f]
  dsimp only
  have eq : ∀ z : ℂ, -I * Complex.sin (n*t) * z * (Complex.cos (n*t) * z) -
      Complex.cos (n*t) * z * (I * Complex.sin (n*t) * z) = -I * z^2 := by
    intro z
    linear_combination -I*z^2 * d
  rw [eq]
  simp [gainLive]
end

end Seeker.Hands213
