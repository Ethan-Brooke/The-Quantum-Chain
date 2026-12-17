/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_every_even_position_on_the_front_has_two_consecutive_pascal_readings
title: The exact formula across the entire moving line, with an undetermined input row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The exact formula across the entire moving line, with an undetermined input row. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheMovingLineOfPairedReadingsAndTheTwoPlaceComparison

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

theorem lineFormula (v : C2) (k : ℕ) (t : ℤ) :
    observe (start v) k t = (response v k (t-1), response v k t) := by
  change wave v ((2*k+1)+1) ⟨2*t,0,↑((2*k+1)+1:ℕ)⟩ = _
  rw [leading,value _ _ _ (t-1) t (by omega) (by omega),
    value _ _ _ t (t+1) (by omega) (by omega)]
  simp only [response,weight,pow_succ,sub_add_cancel]
  apply Prod.ext <;> dsimp only <;> ring

theorem ratio (k : ℕ) :
    ((k:ℂ)+2) * weight (k+1) = 2*I*(2*(k:ℂ)+3) * weight k := by
  have a := Nat.add_one_mul_choose_eq (2*k+1) k
  have b := Nat.choose_mul_succ_eq (2*k+1+1) (k+1)
  rw [show 2*k+1+1+1-(k+1) = k+2 by omega] at b
  have c : (Nat.choose (2*k+1+1) (k+1) : ℂ) = 2 * Nat.choose (2*k+1) k := by
    apply mul_right_cancel₀ (show (k:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
    have h : ((2:ℂ)*k+1+1) * Nat.choose (2*k+1) k =
        (Nat.choose (2*k+1+1) (k+1) : ℂ) * (k+1) := by exact_mod_cast a
    linear_combination -h
  have d : (Nat.choose (2*k+1+1) (k+1) : ℂ) * (2*k+1+1+1) =
      (Nat.choose (2*k+1+1+1) (k+1) : ℂ) * (k+2) := by exact_mod_cast b
  rw [c] at d
  unfold weight
  rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,pow_succ I (k+1)]
  linear_combination -2 * I^(k+1) * I * d

theorem combine (v : C2) (k : ℕ) (t : ℤ) :
    ((k:ℂ)+2) * response v (k+1) t =
      2*I*(2*(k:ℂ)+3) * (response v k (t-1) + response v k (t+1)) := by
  have step (x : ℤ) : countLine (k+1) x = countLine k (x-1) + countLine k (x+1) := rfl
  unfold response
  rw [← mul_assoc,ratio,step,step,sub_add_cancel,add_sub_cancel_right]
  ring

theorem pointLaw (v : C2) : closedLine (start v) := by
  intro k t
  rw [lineFormula,lineFormula,lineFormula]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,combine,sub_add_cancel,add_sub_cancel_right]
end

end Seeker.Relay212
