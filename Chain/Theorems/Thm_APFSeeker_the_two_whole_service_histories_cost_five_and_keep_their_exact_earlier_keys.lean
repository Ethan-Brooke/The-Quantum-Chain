/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_two_whole_service_histories_cost_five_and_keep_their_exact_earlier_keys
title: Every earlier bit persists in the exact five address history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Every earlier bit persists in the exact five address history. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_all_tasks_of_the_unchanged_serving_word_survive_both_preparations
import Theorems.Thm_APFSeeker_the_books_first_differ_by_one_earlier_contact_on_each_side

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

theorem count (b : Bool) : calibration gTwo (paid b) = 5 := by
  cases b
  · exact (Fork240.counts false false).2
  · exact Choice273.fifth

theorem prefixRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    history C hr (src m) (service m b) (served m b) (paid b) 5 := by
  have t := (serve C hc hr m b).2.1
  have en : Executes step (service m b) (src m) (served m b) :=
    (executes_append step _ _ _ _).mpr ⟨_,(merge m b).1,t.1⟩
  have pay := exactPay C hc hr m b
  exact ⟨en,t.2.1,pay,Relative225.price C _ _ _ en _ pay 5 (count b)⟩

theorem absent (m : Memory) (i : Bool) : (base m).1.1 (bit i) = false :=
  Home263.clean m true true _ (by cases i <;> decide)

theorem recorded (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    (served m b).1.1 slot = true ∧ ((served m b).1.1 (bit i) = true ↔ i = b) := by
  have en := (prefixRun C hc hr m b).1
  have off : (src m).1.1 (bit i) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have e := (First224.bookLaw _ (Home263.toLaunch m true true) (bit i)).mpr (Or.inl h)
    exact Bool.false_ne_true ((absent m i).symm.trans e)
  rw [First224.bookLaw _ en,First224.bookLaw _ en,off,exactPay C hc hr,paid,four,
    show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  exact ⟨Or.inr (by cases b <;> decide),by cases b <;> cases i <;> decide⟩

end Seeker.Request274
