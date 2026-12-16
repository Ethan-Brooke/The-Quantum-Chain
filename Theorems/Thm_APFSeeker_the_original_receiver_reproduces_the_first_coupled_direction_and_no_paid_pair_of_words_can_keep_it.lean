/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_original_receiver_reproduces_the_first_coupled_direction_and_no_paid_pair_of_words_can_keep_it
title: The original service, complete carried task and whole bill permit the first match and exclude every paid pair at the chosen momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: The original service, complete carried task and whole bill permit the first match and exclude every paid pair at the chosen momentum. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_two_admitted_interactions_can_reproduce_the_two_successive_readings_even_with_independent_normalizations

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

open APFOne.OccupiedFlight APFOne.TurnWriter

theorem named215 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront 1) (endpoint 1) ∧
    Complete C hr b (nextFront 2) (endpoint 2) ∧
    Complete C hr b (nextFront 3) (endpoint 3) ∧
    Executes step Seeker.Lineage091.flightWord91 (endpoint 1) (endpoint 2) ∧
    test (sampleRow (endpoint 1)) (sampleRow (endpoint 2)) nativeGain ∧
    (∀ {h : Ctx} (v : Word Fr gTwo h) (y : St h), Executes step v (endpoint 2) y →
      ∀ k : ℂ, k ≠ 0 → ¬ test (sampleRow (endpoint 2)) (sampleRow y) k) ∧
    (∀ {g h : Ctx} (u : Word Fr gTwo g) (v : Word Fr g h),
      (InClass C gTwo (launch b) ⟨h,(nextFront 1).append (u.append v)⟩ ↔
        (∃ x y, Executes step u (endpoint 1) x ∧ Executes step v x y) ∧
        calibration gTwo (keys ∪ (charge u ∪ charge v)) ≤ cap C gTwo) ∧
      (∀ (x : St g) (y : St h), Executes step u (endpoint 1) x → Executes step v x y →
        ∀ a d : ℂ, a ≠ 0 → d ≠ 0 →
        ¬ (test (sampleRow (endpoint 1)) (sampleRow x) a ∧
           test (sampleRow x) (sampleRow y) d))) := by
  obtain ⟨r,s,l,m,n,_,_⟩ := twoFlights C hc hr b 1
  have e := (Seeker.Lineage091.lapRuns91 _ _).1.mpr (forwardStep 1)
  refine ⟨r,s,l,m,n,e,first,fun v _ p => secondWord v p,?_⟩
  intro g h u v
  refine ⟨?_,fun _ _ p q => twoWords u v p q⟩
  rw [l.2.2.2.2.2,charge_append]
  apply and_congr_left'
  simp only [executes_append]
  constructor
  · rintro ⟨y,x,p,q⟩
    exact ⟨x,y,p,q⟩
  · rintro ⟨x,y,p,q⟩
    exact ⟨y,x,p,q⟩
end

end Seeker.Return215
