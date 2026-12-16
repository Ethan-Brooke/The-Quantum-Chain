/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_parity_of_the_actual_flight_folds_the_count_sign_into_the_other_momentum
title: The count sign shifts a finite field between the two nodes with a clock phase and its inverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The count sign shifts a finite field between the two nodes with a clock phase and its inverse. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_original_flight_has_finite_support_and_an_exact_count_parity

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

theorem phaseJump (a : Momentum) (p : V3) :
    ph (shifted a) p = ph a p * I ^ (-height p) := by
  unfold ph
  have e : I ^ (-height p) =
      Complex.exp (((-height p : ℤ):ℂ) * ((Real.pi : ℂ) / 2 * I)) := by
    rw [Complex.exp_int_mul,Complex.exp_pi_div_two_mul_I]
  rw [e,← Complex.exp_add]
  congr 1
  simp only [phaseAt,shifted,height,Int.cast_neg,Int.cast_add]
  ring

theorem countPhase (j : ℕ) (p : V3) (h : height p % 2 = (j:ℤ) % 2) :
    (signAt p : ℂ) = parityUnit j * I ^ (-height p) ∧
    I ^ (-height p) * (signAt p : ℂ) = otherUnit j := by
  have per : I ^ (-height p) = I ^ ((-height p) % 4) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv (-height p) 4]
    rw [zpow_add₀ I_ne_zero,_root_.zpow_mul,show I ^ (4:ℤ) = 1 by
      rw [zpow_ofNat]; exact Complex.I_pow_four,_root_.one_zpow,mul_one]
  rw [per]
  have h3 : I ^ 3 = -I := by rw [pow_succ,Complex.I_sq]; ring
  unfold signAt parityUnit otherUnit
  rcases (show height p % 4 = 0 ∨ height p % 4 = 1 ∨
      height p % 4 = 2 ∨ height p % 4 = 3 by omega) with e|e|e|e
  · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),show -height p % 4 = 0 by omega]
    norm_num
  · rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),show -height p % 4 = 3 by omega]
    norm_num [h3,Complex.I_sq]
  · rw [if_neg (by omega),if_pos (by omega),if_pos (by omega),show -height p % 4 = 2 by omega]
    norm_num [Complex.I_sq]
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),show -height p % 4 = 1 by omega]
    norm_num [Complex.I_sq]

theorem signTimes (a : Momentum) (j : ℕ) (p : V3) (h : height p % 2 = (j:ℤ) % 2) :
    ph a p * signAt p = parityUnit j * ph (shifted a) p ∧
    ph (shifted a) p * signAt p = otherUnit j * ph a p := by
  rw [phaseJump]
  obtain ⟨u,v⟩ := countPhase _ _ h
  constructor
  · rw [u]; ring
  · rw [mul_assoc,v,mul_comm]
end

end Seeker.Hands213
