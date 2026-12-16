/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_quarter_shift_reads_the_spatial_sign_and_tracks_one_native_tick
title: A quarter shift reads the position phase used by each direction of flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: A quarter shift reads the position phase used by each direction of flight. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePositionSignAndTwoReadingsAtTheThirdRootOfUnity

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem shift (p : V3) (a : Momentum) :
    ph (shifted a) p = ph a p * tag p := by
  unfold tag ph
  rw [← Complex.exp_add]
  congr 1
  simp [phaseAt,shifted]
  ring

theorem near (k : Fin 3) (p : V3) :
    tag (behind k p) = I * tag p ∧ tag (ahead k p) = -I * tag p := by
  unfold tag ph
  constructor
  · rw [← Complex.exp_pi_div_two_mul_I,← Complex.exp_add]
    congr 1
    fin_cases k <;> simp [phaseAt,shifted,behind] <;> ring
  · rw [← Complex.exp_neg_pi_div_two_mul_I,← Complex.exp_add]
    congr 1
    fin_cases k <;> simp [phaseAt,shifted,ahead] <;> ring

theorem localTick (x : V3 → Num4) (k : Fin 3) (q : V3) (c : ℂ)
    (h : ∀ p, rowLaw (c * tag p) (x p)) :
    rowLaw (I*c * tag q) (tickField k x q) := by
  have a : (toC (tickField k x q)).1 =
      (toC (x (behind k q))).1 + I * (toC (x (behind k q))).2 := by
    simp [toC,tickField,relay]
    ring_nf
    simp [I_sq]
    ring
  have b : (toC (tickField k x q)).2 =
      (toC (x (ahead k q))).1 - I * (toC (x (ahead k q))).2 := by
    simp [toC,tickField,relay]
    ring_nf
    simp [I_sq]
  constructor
  · rw [a,map_add,map_mul,conj_I,(h _).1,(h _).2,(near k q).1]
    ring
  · rw [b,map_sub,map_mul,conj_I,(h _).1,(h _).2,(near k q).2]
    ring

theorem fieldTick (c : ℂ) (F : JField) (k : Fin 3) (h : fieldLaw c F) :
    fieldLaw (I*c) (tickSecond k F) := by
  intro p q
  constructor
  · rw [mul_assoc I]
    exact localTick (fun v => (F p v).1) k q (c * tag p) (fun v => (h p v).1)
  · have e : -(I*c * tag p * tag q) = I * (-(c * tag p)) * tag q := by ring
    rw [e]
    apply localTick (fun v => (F p v).2)
    intro v
    rw [neg_mul]
    exact (h p v).2
end

end Seeker.Return215
