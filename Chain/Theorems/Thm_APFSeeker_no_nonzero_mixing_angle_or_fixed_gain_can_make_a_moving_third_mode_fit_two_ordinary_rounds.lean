/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_no_nonzero_mixing_angle_or_fixed_gain_can_make_a_moving_third_mode_fit_two_ordinary_rounds
title: On the third axis the same ordinary flight cannot keep matching a nonzero mixing term for any common gain when the scaled momentum has nonzero sine
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: On the third axis the same ordinary flight cannot keep matching a nonzero mixing term for any common gain when the scaled momentum has nonzero sine. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_away_from_zero_sine_no_two_successive_native_flights_match_the_same_coupled_third_momentum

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

theorem incompatible (R B : M2) (v w : Hand) (a d : ℂ) (hd : d ≠ 0)
    (first : factor • (R *ᵥ v) = a • (R *ᵥ v) + d • w)
    (second : factor • (R *ᵥ (factor • (R *ᵥ v))) =
      a • (R *ᵥ (factor • (R *ᵥ v))) + d • (factor • (B *ᵥ w))) :
    R *ᵥ w = B *ᵥ w := by
  have x := congrArg (fun y => R *ᵥ y) first
  rw [mulVec_smul,mulVec_add,mulVec_smul,mulVec_smul] at x
  rw [mulVec_smul,smul_comm a factor,smul_comm d factor,← smul_add] at second
  have f := smul_right_injective Hand gainLive second
  exact smul_right_injective Hand hd (add_left_cancel (x.symm.trans f))

theorem movingLimit (u : Bool) (n : ℕ) (k μ s : ℝ)
    (hk : Real.sin (s*k) ≠ 0) (hm : Real.sin (s*μ) ≠ 0)
    (g : ℂ) (hg : g ≠ 0) :
    ¬ (fits (actual u n) (actual u (n+1)) id id g μ s (0,0,k) ∧
       fits (actual u (n+1)) (actual u (n+2)) id id g μ s (0,0,k)) := by
  rintro ⟨f,l⟩
  let t := s*k
  let a : Momentum := (0,0,(t:ℂ))
  let v := readAt (actual u n) a
  let w := readAt (actual u n) (shifted a)
  have h : kC s (0,0,k) = a := by simp [kC,a,t]
  have ht : Complex.sin (t:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact_mod_cast hk
  have hd : g * (I * Complex.sin ((s:ℂ) * μ)) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sin]
    exact mul_ne_zero hg (mul_ne_zero I_ne_zero (by exact_mod_cast hm))
  have hv (m : ℕ) : readAt (actual u (m+1)) a =
      factor • (roundM a *ᵥ readAt (actual u m) a) := (bothHands a u m).1
  have hw : readAt (actual u (n+1)) (shifted a) = factor • (roundBackM a *ᵥ w) := by
    rw [← (show roundM (reflected a) = roundBackM a from (axis t).2)]
    exact (bothHands a u n).2
  have p := (halves _ _ _ _ _ _ _ _ _ h f).1
  have q := (halves _ _ _ _ _ _ _ _ _ h l).1
  rw [hv n] at p
  rw [hv (n+1),hv n,hw] at q
  have z := separate t ht w (incompatible (roundM a) (roundBackM a) v w _ _ hd p q)
  exact carried (shifted a) u n (Prod.ext (congrFun z 0) (congrFun z 1))
end

end Seeker.Scope214
