/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_the_positive_coefficients_and_the_two_source_phases_are_uniquely_recovered_from_the_four_readings
title: Positive coefficients determine the two required held phases among all sixteen choices for the fixed reading and momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: Positive coefficients determine the two required held phases among all sixteen choices for the fixed reading and momentum. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_momentum_and_the_executed_knock_supply_the_two_directions_of_the_same_return

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem signs (r z c d u v : ℝ) (hr : r = -1 ∨ r = 1) (hz : z = -1 ∨ z = 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 < u) (hv : 0 < v)
    (e : v-u = c*r-d*z) (f : -(u+v) = c*z+d*r) : r = -1 ∧ z = -1 := by
  rcases hr with hr|hr <;> rcases hz with hz|hz <;> subst r z <;>
    first | exact ⟨rfl,rfl⟩ | exfalso; linarith

theorem heldSigns (a : Pair) :
    let q := vector a
    ((q.r : ℝ) = -1 ∨ (q.r : ℝ) = 1) ∧
    ((q.x : ℝ) = -1 ∨ (q.x : ℝ) = 1) ∧
    (- (q.y : ℝ) = -1 ∨ - (q.y : ℝ) = 1) ∧
    ((q.z : ℝ) = -1 ∨ (q.z : ℝ) = 1) := by
  simp [vector,APFMark.Inside.signZ]
  split_ifs <;> norm_num
  simp_all

theorem phaseOfSigns (a : Pair)
    (h : (vector a).r = -1 ∧ (vector a).x = -1 ∧ (vector a).y = 1 ∧ (vector a).z = -1) :
    a = (1,2) := by
  have check : ∀ p : Fin 4, ∀ t : Fin 4,
      (vector (p,t)).r = -1 ∧ (vector (p,t)).x = -1 ∧ (vector (p,t)).y = 1 ∧
      (vector (p,t)).z = -1 → (p,t) = (1,2) := by decide +kernel
  exact check a.1 a.2 h

theorem classify (s : Room) (a : Pair) (c d u v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 < u) (hv : 0 < v) :
    answer u v = (c : ℂ) • (free freq *ᵥ hands (prepared a s)) +
      (d : ℂ) • hands (struck a s) ↔ a = (1,2) ∧ c = u ∧ d = v := by
  constructor
  · intro e
    rw [moving,hitting] at e
    have l := congrArg Complex.re (congrFun e (.inl 0))
    have m := congrArg Complex.re (congrFun e (.inl 1))
    have n := congrArg Complex.im (congrFun e (.inr 0))
    have o := congrArg Complex.im (congrFun e (.inr 1))
    simp [answer,split] at l m n o
    obtain ⟨r,x,y,z⟩ := heldSigns a
    have h := signs _ _ c d u v r z hc hd hu hv (by linarith only [m]) (by linarith only [n])
    have k := signs _ _ c d u v y x hc hd hu hv (by linarith only [l]) (by linarith only [o])
    have hy : ((vector a).y : ℝ) = 1 := neg_inj.mp k.1
    have p : a = (1,2) := by
      apply phaseOfSigns
      exact_mod_cast (show ((vector a).r : ℝ) = -1 ∧ ((vector a).x : ℝ) = -1 ∧
        ((vector a).y : ℝ) = 1 ∧ ((vector a).z : ℝ) = -1 from ⟨h.1,k.2,hy,h.2⟩)
    rw [h.1,h.2] at m n
    exact ⟨p,by linarith only [m,n],by linarith only [m,n]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (directions s _ _).symm

end Seeker.Mass207
