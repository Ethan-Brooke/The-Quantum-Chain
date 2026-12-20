/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_one_intermediate_update_decides_the_sense_of_a_held_gate_permutation
title: On reversible gate rearrangements one internal update at one phase decides common knock covariance
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: On reversible gate rearrangements one internal update at one phase decides common knock covariance. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AFixedExchangeOfGateContentsAtTheTwoOriginalRingPlaces

set_option autoImplicit false

namespace Seeker.Orient283

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- The probe compares gate zero just after the sign of phase one is
    turned low and a single simultaneous gate update is made. -/
theorem firstGate (z : Fin 8 → Fin 8) (f : Fin 4 → Fin 4) (inj : Function.Injective f)
    (acts : ∀ p, reorder z (held p) = held (f p)) :
    (eightStep false (eight 1) (z 0) = eightStep false (eight (f 1)) 0) ↔
      ∀ p : Fin 4, f (p+1) = f p + 1 := by
  have bits (p : Fin 4) : input p = input (f p) := congrArg Prod.fst (acts p)
  have related (p : Fin 4) : f (p+2) = f p + 2 := by
    have arithmetic : ∀ i j : Fin 4, input i = input j → i ≠ j → j = i+2 := by decide
    apply arithmetic
    · rw [← bits,← bits]
      exact (show ∀ i : Fin 4, input i = input (i+2) by decide) p
    · exact fun e => (show ∀ i : Fin 4, i ≠ i+2 by decide) p (inj e)
  have col (p : Fin 4) : eight p (z 0) = eight (f p) 0 :=
    congrArg (fun r : Stage => r.2 0) (acts p)
  have t : ∀ d e : Fin 4, ∀ j : Fin 8, (input 0, input 1, eight 0 j, eight 1 j, eight 2 j, eight 3 j) =
      (input d, input e, eight d 0, eight e 0, eight (d+2) 0, eight (e+2) 0) →
      (eightStep false (eight 1) j = eightStep false (eight e) 0 ↔ e = d+1) := by
    decide
  have colAll : (input 0,input 1,eight 0 (z 0),eight 1 (z 0),eight 2 (z 0),eight 3 (z 0)) =
      (input (f 0),input (f 1),eight (f 0) 0,eight (f 1) 0,eight (f 0+2) 0,eight (f 1+2) 0) := by
    rw [bits 0,bits 1,col 0,col 1,col 2,col 3]
    rw [show f 2 = f 0+2 from related 0,show f 3 = f 1+2 from related 1]
  rw [t _ _ _ colAll]
  constructor
  · intro h p
    have a := related 0
    have b := related 1
    change f 2 = f 0 + 2 at a
    change f 3 = f 1 + 2 at b
    have m : ∀ d e g k : Fin 4, e = d+1 → g = d+2 → k = e+2 →
        g = e+1 ∧ k = g+1 ∧ d = k+1 := by decide
    obtain ⟨j,l,o⟩ := m _ _ _ _ h a b
    fin_cases p
    · exact h
    · exact j
    · exact l
    · exact o
  · exact fun h => h 0

theorem mismatch :
    eightStep false (eight 1) (exchangeGate 0) = false ∧
    eightStep false (eight (-1)) 0 = true := ⟨rfl,rfl⟩

end Seeker.Orient283
