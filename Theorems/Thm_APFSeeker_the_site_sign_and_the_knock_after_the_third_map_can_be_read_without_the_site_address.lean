/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_site_sign_and_the_knock_after_the_third_map_can_be_read_without_the_site_address
title: On either live row a gate value and the local entry recover the count sign and the exact signed map of Sib 523
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: On either live row a gate value and the local entry recover the count sign and the exact signed map of Sib 523. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_flight_phase_and_the_held_gate_have_the_same_four_step_period

set_option autoImplicit false

namespace Seeker.Mark216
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
noncomputable section

theorem decode (u b : Bool) (n : ℕ) (h : polar b * (-I)^n = parityUnit n)
    (q : V3) (live : actual u n q ≠ 0) :
    (signedValue u b (actual u n q) = actual u n q ↔ signAt q = 1) := by
  rw [signedAt u n b h]
  constructor
  · intro e
    by_contra bad
    have neg : signAt q = -1 := by unfold signAt at *; split <;> simp_all
    rw [neg] at e
    have k : (-1 - 1 : ℂ) • actual u n q = 0 := by
      rw [sub_smul,one_smul]
      simpa using sub_eq_zero.mpr e
    exact live ((smul_eq_zero.mp k).resolve_left (by norm_num))
  · intro e
    simp [e]

theorem exactKnock (q : V3) (v : Num4) :
    toC (siteKnock q v) = spin 0 1 q (toC v) := by
  rw [siteKnock,APFSib.KnockStep.the_knock_after_the_third_map_is_i_times_the_exchange_of_the_parts]
  have e : ((coef 1 q : ℤ):ℂ) = (signAt q:ℂ) := by
    unfold coef signAt
    split <;> simp
  apply Prod.ext <;> simp only [RoundWalk.scaleN,toC,Int.cast_neg,Int.cast_mul,e,spin]
  · linear_combination -(signAt q:ℂ) * (v.z:ℂ) * I_sq
  · linear_combination -(signAt q:ℂ) * (v.x:ℂ) * I_sq

theorem calculated (u b : Bool) (n : ℕ) (h : polar b * (-I)^n = parityUnit n)
    (q : V3) :
    readKnock u b (actual u n q) = toC (siteKnock q (selectRow u ((endpoint n).1.2 site q))) := by
  rw [exactKnock]
  change readKnock u b (actual u n q) = spin 0 1 q (actual u n q)
  rw [readKnock,signedAt u n b h]
  simp only [spin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,zero_add,mul_one,mul_assoc]

theorem wholePacket (u b : Bool) (n : ℕ) (h : polar b * (-I)^n = parityUnit n) :
    (fun q => readKnock u b (actual u n q)) = turnAt 0 1 (actual u n) := by
  funext q
  exact (calculated u b n h q).trans (exactKnock _ _)

end

end Seeker.Mark216
