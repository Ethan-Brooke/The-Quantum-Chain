/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_ten_native_ticks_preserve_row_addition_and_the_common_quarter_turn
title: The isolated input at the source propagates additively and commutes with a quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The isolated input at the source propagates additively and commutes with a quarter turn. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoSensesInOneNativeTenTickFlight

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem adds (v w : Num4) (p : V3) :
    stream (add4 v w) p = add4 (stream v p) (stream w p) := by
  have e : enter (add4 v w) = (fun q => add4 (enter v q) (enter w q)) := by
    funext q
    by_cases h : q = site
    · simp only [enter,onlyAt,h,if_true]
    · simp [enter,onlyAt,h,add4]
  simp only [stream,roundOn,march,e,tick_add]

theorem quarter (v : Num4) (p : V3) :
    stream (iTurn v) p = iTurn (stream v p) := by
  have e : enter (iTurn v) = (fun q => iTurn (enter v q)) := by
    funext q
    by_cases h : q = site
    · simp only [enter,onlyAt,h,if_true]
    · simp only [enter,onlyAt,if_neg h]; rfl
  simp only [stream,roundOn,march,e,APFOne.AWaysCarrying.tick_iTurn]

theorem scale (v : Num4) (p : V3) (k : ℤ) :
    stream (mult k v) p = mult k (stream v p) := by
  induction k using Int.induction_on with
  | zero =>
    have h := adds (mult 0 v) (mult 0 v) p
    have z : add4 (mult 0 v) (mult 0 v) = mult 0 v := by ext <;> simp [mult,add4]
    rw [z] at h
    simp only [add4,Num4.ext_iff,mult,zero_mul] at h
    ext <;> simp only [mult,zero_mul] <;> omega
  | succ n ih =>
    have h : mult (↑n+1) v = add4 (mult (↑n) v) v := by ext <;> simp [add4,mult,add_mul]
    rw [h,adds,ih]
    ext <;> simp [mult,add4,add_mul]
  | pred n ih =>
    have h : add4 (mult (-↑n-1) v) v = mult (-↑n) v := by ext <;> simp [add4,mult,sub_mul]
    have e := adds (mult (-↑n-1) v) v p
    rw [h,ih] at e
    simp only [add4,mult,sub_mul,one_mul,Num4.ext_iff] at e ⊢
    omega

end

end Seeker.Join219
