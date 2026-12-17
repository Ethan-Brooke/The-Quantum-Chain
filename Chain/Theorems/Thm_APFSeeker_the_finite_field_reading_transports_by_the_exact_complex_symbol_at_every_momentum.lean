/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_finite_field_reading_transports_by_the_exact_complex_symbol_at_every_momentum
title: Actual finite sums on the grid propagate by the native symbol with the same axis signs as the plane waves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: Actual finite sums on the grid propagate by the native symbol with the same axis signs as the plane waves. All physical claims concern the given original service and the specified field reading.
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

theorem sums (a : Momentum) (F : Packet) (h : bounded F) :
    HasSum (fun p => ph a p * (F p).1) (reading a F).1 ∧
    HasSum (fun p => ph a p * (F p).2) (reading a F).2 := by
  obtain ⟨S,e⟩ := h
  constructor
  · exact (summable_of_ne_finset_zero (s := S) (f := fun p => ph a p * (F p).1)
      (fun p hp => by simp [e p hp])).hasSum
  · exact (summable_of_ne_finset_zero (s := S) (f := fun p => ph a p * (F p).2)
      (fun p hp => by simp [e p hp])).hasSum

theorem firstPhase (a : Momentum) (k : Fin 3) (p : V3) :
    ph a (ahead k p) = Complex.exp (-(I * kAt a k)) * ph a p := by
  have e : phaseAt a (ahead k p) = phaseAt a p + kAt a k := by
    fin_cases k <;> simp [phaseAt,ahead,kAt] <;> ring
  unfold ph
  rw [e,← Complex.exp_add]
  congr 1
  ring

theorem secondPhase (a : Momentum) (k : Fin 3) (p : V3) :
    ph a (behind k p) = Complex.exp (I * kAt a k) * ph a p := by
  have e : phaseAt a (behind k p) = phaseAt a p - kAt a k := by
    fin_cases k <;> simp [phaseAt,behind,kAt] <;> ring
  unfold ph
  rw [e,← Complex.exp_add]
  congr 1
  ring

theorem tickLaw (a : Momentum) (F : Packet) (h : bounded F) (k : Fin 3) :
    reading a (cTick k F) = cdiag (kAt a k) (cRelay (reading a F)) := by
  obtain ⟨x,y⟩ := sums a F h
  have r : HasSum (fun p => ph a p * (cTick k F p).1)
      (Complex.exp (-(I * kAt a k)) * ((reading a F).1 + I * (reading a F).2)) := by
    apply (forward k).hasSum_iff.mp
    refine ((x.add (y.mul_left I)).mul_left _).congr_fun ?_
    intro p
    have f : behind k (ahead k p) = p := (forward k).left_inv p
    change ph a (ahead k p) * (cRelay (F (behind k (ahead k p)))).1 = _
    rw [f,firstPhase]
    simp only [cRelay]
    ring
  have l : HasSum (fun p => ph a p * (cTick k F p).2)
      (Complex.exp (I * kAt a k) * ((reading a F).1 - I * (reading a F).2)) := by
    apply (forward k).symm.hasSum_iff.mp
    refine ((x.sub (y.mul_left I)).mul_left _).congr_fun ?_
    intro p
    have f : ahead k (behind k p) = p := (forward k).right_inv p
    change ph a (behind k p) * (cRelay (F (ahead k (behind k p)))).2 = _
    rw [f,secondPhase]
    simp only [cRelay]
    ring
  exact Prod.ext r.tsum_eq l.tsum_eq

theorem roundLaw (a : Momentum) (F : Packet) (h : bounded F) :
    reading a (cRound F) = symb a (reading a F) := by
  have y := finiteTick _ h 1
  rw [cRound,tickLaw _ _ (finiteTick _ y 2),tickLaw _ _ y,tickLaw _ _ h]
  rfl

theorem pointRead (a : Momentum) (v : C2) : reading a (start v) = v := by
  unfold reading
  have h : ph a site = 1 := by simp [ph,phaseAt,site]
  rw [tsum_eq_single site (fun p e => by simp [start,e]),
    tsum_eq_single site (fun p e => by simp [start,e])]
  simp [h,start]
end

end Seeker.Hands213
