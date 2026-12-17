/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_two_commuting_moves_give_the_binomial_coefficient_on_every_reached_line
title: Pascal counting for an additive walk with two commuting endomorphisms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Pascal counting for an additive walk with two commuting endomorphisms. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoCommutingDirectionsOfTheUninterruptedFront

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

variable {A : Type} [AddCommMonoid A] (L R : A →+ A) (v : A)

theorem outside (n : ℕ) (y : ℤ) (h : y < -(n : ℤ) ∨ n < y) :
    march L R v n y = 0 := by
  induction n generalizing y with
  | zero => simp [march,show y ≠ 0 by omega]
  | succ n ih => rw [march,ih _ (by omega),ih _ (by omega),map_zero,map_zero,add_zero]

theorem pascal (comm : Function.Commute L R) (p q : ℕ) :
    march L R v (p+q) ((p:ℤ)-q) =
      Nat.choose (p+q) p • L^[p] (R^[q] v) := by
  generalize eq : p+q = n
  induction n generalizing p q with
  | zero =>
    have a : p = 0 := by omega
    have b : q = 0 := by omega
    subst p q
    simp [march]
  | succ n ih =>
    rw [march]
    cases p with
    | zero =>
      have e : q = n+1 := by omega
      subst q
      rw [outside L R v n _ (by omega), map_zero,zero_add,
        show ((0:ℕ):ℤ) - (↑(n+1:ℕ)) + 1 = (↑(0:ℕ):ℤ) - n by omega,
        ih 0 n (by omega)]
      simp [Function.iterate_succ_apply']
    | succ a =>
      cases q with
      | zero =>
        have e : a = n := by omega
        subst a
        rw [outside L R v n (↑(n+1:ℕ) - ↑(0:ℕ) + 1) (by omega),
          map_zero,add_zero,show (↑(n+1:ℕ):ℤ) - ↑(0:ℕ) - 1 = (n:ℤ) - ↑(0:ℕ) by omega,
          ih n 0 (by omega)]
        simp [Function.iterate_succ_apply']
      | succ b =>
        rw [show (↑(a+1:ℕ):ℤ) - ↑(b+1:ℕ) - 1 = (a:ℤ) - ↑(b+1:ℕ) by omega,
          show (↑(a+1:ℕ):ℤ) - ↑(b+1:ℕ) + 1 = ↑(a+1:ℕ) - (b:ℤ) by omega,
          ih a (b+1) (by omega),ih (a+1) b (by omega),map_nsmul,map_nsmul,
          (comm.symm.iterate_right (a+1)) (R^[b] v),Nat.choose_succ_succ,add_smul]
        simp only [Function.iterate_succ_apply']
end

end Seeker.Relay212
