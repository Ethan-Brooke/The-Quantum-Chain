/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_one_pair_of_transverse_moves_reduces_to_two_shifts_with_a_common_phase
title: Cancellation of the mixed terms leaves an ordinary Pascal walk on the even transverse coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Cancellation of the mixed terms leaves an ordinary Pascal walk on the even transverse coordinates. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_commuting_moves_give_the_binomial_coefficient_on_every_reached_line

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

theorem LR (f : Line) (x : ℤ) :
    pos (neg f) x = I * (f (x-2) + f (x+2)) := by
  simp [pos,neg,show x-1-1 = x-2 by omega,show x+1+1 = x+2 by omega]
  ring_nf
  rw [I_sq]
  ring

theorem RL (f : Line) (x : ℤ) :
    neg (pos f) x = I * (f (x-2) + f (x+2)) := by
  simp [pos,neg,show x-1-1 = x-2 by omega,show x+1+1 = x+2 by omega]
  ring_nf
  rw [I_sq]
  ring

theorem commute : Function.Commute pos neg := by
  intro f
  funext x
  rw [LR,RL]

theorem central (k : ℕ) (u : ℂ) (x : ℤ) :
    center k u (2*x) = I^k * countLine k x * u := by
  induction k generalizing x with
  | zero =>
    by_cases h : x = 0 <;> simp [center,countLine,march,point,h]
  | succ n ih =>
    have h : center (n+1) u = pos (neg (center n u)) :=
      Function.iterate_succ_apply' _ _ _
    rw [h,LR,show 2*x-2 = 2*(x-1) by omega,show 2*x+2 = 2*(x+1) by omega,ih,ih,pow_succ]
    simp only [countLine,march,AddMonoidHom.id_apply]
    ring

theorem scalarCount (p q : ℕ) :
    countLine (p+q) ((p:ℤ)-q) = (Nat.choose (p+q) p : ℂ) := by
  have h := pascal (AddMonoidHom.id ℂ) (AddMonoidHom.id ℂ) 1
    (by intro x; rfl) p q
  simpa [countLine, nsmul_eq_mul] using h

theorem parityCount (k : ℕ) (x : ℤ) (h : ((k:ℤ)+x) % 2 ≠ 0) :
    countLine k x = 0 := by
  induction k generalizing x with
  | zero => simp [countLine,march,show x ≠ 0 by omega]
  | succ n ih =>
    have e : countLine (n+1) x = countLine n (x-1) + countLine n (x+1) := rfl
    rw [e,ih _ (by omega),ih _ (by omega),add_zero]
end

end Seeker.Relay212
