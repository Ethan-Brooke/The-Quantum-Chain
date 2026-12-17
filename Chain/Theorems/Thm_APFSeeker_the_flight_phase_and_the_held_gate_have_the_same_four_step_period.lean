/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_flight_phase_and_the_held_gate_have_the_same_four_step_period
title: The raw row phase and the four-step reading of gate seven fix the sign of every occupied site
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The raw row phase and the four-step reading of gate seven fix the sign of every occupied site. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTimedRingAndTheTwoReadingsOfTheSignedKnock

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

theorem tagOf (q : V3) : Return215.tag q = I ^ (-Coupling.height q) := by
  simpa [Return215.tag,ph,phaseAt] using phaseJump 0 q

theorem atFlight (n : ℕ) : fieldLaw ((-I)^n) (endpoint n).1.2 := by
  induction n with
  | zero =>
    rw [pow_zero]
    change fieldLaw 1 served.1.2
    rw [ground]
    intro p q
    unfold impulse TwoWaysGrid.onlyAtJ
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      norm_num [jointLaw,rowLaw,Return215.tag,ph,phaseAt,site,origin,toC,map_ofNat]
    · exact lawZero _
  | succ n h =>
    have a := fieldTick _ _ 0 (fieldTick _ _ 2 (fieldTick _ _ 1 h))
    have e : I * (I * (I * (-I)^n)) = (-I)^(n+1) := by
      rw [← mul_assoc I I,I_mul_I,pow_succ]
      ring
    rw [e] at a
    change fieldLaw _ ((fly^[n+1]) served.1.2)
    rw [Function.iterate_succ_apply']
    exact a

theorem phaseIndex (n : ℕ) : (nextPhase 0 n).val = n%4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((nextPhase 0 n).val + 1) % 4 = _
    rw [ih]
    omega

theorem gatePhase (n : ℕ) :
    polar (Interface149.eight (nextPhase 0 n) 7) * (-I)^n = parityUnit n := by
  have per : (-I)^n = (-I)^(n%4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4]
    rw [pow_add,pow_mul,show (-I)^4 = 1 by rw [show (-I)^4=I^4 by ring,Complex.I_pow_four],one_pow,mul_one]
  rw [per]
  have d := phaseIndex n
  unfold parityUnit
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with e|e|e|e
  · rw [show nextPhase 0 n = 0 by apply Fin.ext; change (nextPhase 0 n).val = 0; omega,e,if_pos (by omega)]
    change (1:ℂ) * (-I)^0 = 1
    simp
  · rw [show nextPhase 0 n = 1 by apply Fin.ext; change (nextPhase 0 n).val = 1; omega,e,if_neg (by omega),pow_one]
    change (-1:ℂ) * -I = I
    ring
  · rw [show nextPhase 0 n = 2 by apply Fin.ext; change (nextPhase 0 n).val = 2; omega,e,if_pos (by omega)]
    change (-1:ℂ) * (-I)^2 = 1
    simp [Complex.I_sq]
  · rw [show nextPhase 0 n = 3 by apply Fin.ext; change (nextPhase 0 n).val = 3; omega,e,if_neg (by omega)]
    change (1:ℂ) * (-I)^3 = I
    rw [pow_succ]
    simp [Complex.I_sq]

theorem signedAt (u : Bool) (n : ℕ) (b : Bool) (phase : polar b * (-I)^n = parityUnit n)
    (q : V3) : signedValue u b (actual u n q) = (signAt q : ℂ) • actual u n q := by
  by_cases h : Coupling.height q % 2 = (n:ℤ)%2
  · have s : (signAt q : ℂ) = polar b * ((-I)^n * Return215.tag q) := by
      rw [← mul_assoc,phase,tagOf]
      exact (countPhase n q h).1
    have l := atFlight n site q
    rw [show Return215.tag site = 1 by simp [Return215.tag,ph,phaseAt,site],mul_one] at l
    have z : rowLaw (if u then (-I)^n * Return215.tag q else -((-I)^n * Return215.tag q))
        (selectRow u ((endpoint n).1.2 site q)) := by
      cases u
      · exact l.2
      · exact l.1
    change signedValue u b (toC (selectRow u ((endpoint n).1.2 site q))) =
      (signAt q : ℂ) • toC (selectRow u ((endpoint n).1.2 site q))
    apply Prod.ext
    · simp only [signedValue,Prod.smul_fst,smul_eq_mul,z.1,s,rowPolar]
      cases u <;> simp <;> ring
    · simp only [signedValue,Prod.smul_snd,smul_eq_mul,z.2,s,rowPolar]
      cases u <;> simp <;> ring
  · rw [(actualSpace u n).2 q h]
    simp [signedValue]

end

end Seeker.Mark216
