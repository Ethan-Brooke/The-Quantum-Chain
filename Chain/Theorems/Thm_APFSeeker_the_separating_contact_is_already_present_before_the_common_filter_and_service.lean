/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_separating_contact_is_already_present_before_the_common_filter_and_service
title: The early capture alone produces the distinguishing entry that the receiver later reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The early capture alone produces the distinguishing entry that the receiver later reads. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_whole_service_histories_cost_five_and_keep_their_exact_earlier_keys

set_option autoImplicit false

namespace Seeker.Request274

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)

theorem prior (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    (base m).1.1 (bit i) = false ∧
    ((planted b (base m)).1.1 (bit i) = true ↔ i = b) ∧
    ((gate m b).1.1 (bit i) = true ↔ i = b) ∧
    ((served m b).1.1 (bit i) = true ↔ i = b) := by
  have t := (serve C hc hr m b).2.1
  have afterRun := (recorded C hc hr m b i).2
  have miss : (Sum.inl (bit i) : Rec gTwo) ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    cases i <;> decide
  have firstBit := afterRun
  rw [First224.bookLaw _ t.1,t.2.2.1,or_iff_left miss] at firstBit
  have en : Executes step carry (planted b (base m)) (gate m b) := by
    apply filterRun
    rw [point _ _ (loaded m),onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact (numeric (reference m) b).2.2.2.2.1
  have pre := firstBit
  rw [First224.bookLaw _ en,one,or_iff_left (by cases i <;> decide)] at pre
  exact ⟨absent m i,pre,firstBit,afterRun⟩

theorem onlyDifference (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (k : TiedGrid.Rc) (l : k ≠ bit false) (p : k ≠ bit true) :
    (served m false).1.1 k = (served m true).1.1 k := by
  apply Bool.eq_iff_iff.mpr
  rw [First224.bookLaw _ (prefixRun C hc hr m false).1,
    First224.bookLaw _ (prefixRun C hc hr m true).1,exactPay C hc hr,exactPay C hc hr]
  simp [paid,l,p]

end Seeker.Request274
