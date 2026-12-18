/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_earlier_entry_separates_physical_profiles_before_and_after_any_five_address_return
title: A physical continuation distinguishes the two profiles at the input and after arbitrary returns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: A physical continuation distinguishes the two profiles at the input and after arbitrary returns. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_of_two_positive_reads_succeeds_before_the_first_action_is_taken
import Theorems.Thm_APFSeeker_a_sixth_key_is_necessary_to_destroy_the_answer_in_any_paid_future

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

theorem separates (C : NNReal) (hc : 1 ≤ C) (x y : Room)
    (p : x.1.1 (bit false) = true) (q : y.1.1 (bit false) ≠ true) :
    cls C x ≠ cls C y := by
  have fit : calibration gTwo (charge (approach false)) ≤ cap C gTwo := by
    rw [approachKeys]
    exact le_trans (by simp [calibration]) (Fork240.capacity C hc)
  have h : InClass C gTwo x ⟨both,approach false⟩ :=
    ⟨⟨_,(reading x false _).mpr ⟨p,rfl⟩⟩,fit⟩
  intro eq
  obtain ⟨z,en⟩ := ((Source241.sameAt C eq (approach false)).mp h).1
  exact q ((reading y false z).mp en).1

theorem beforeAndAfter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    cls C (gate m false) ≠ cls C (gate m true) ∧
    cls C (served m false) ≠ cls C (served m true) := by
  have a := prior C hc hr m false false
  have b := prior C hc hr m true false
  exact ⟨separates C hc _ _ (a.2.2.1.mpr rfl)
      (fun h => Bool.false_ne_true (b.2.2.1.mp h)),
    separates C hc _ _ (a.2.2.2.mpr rfl) (fun h => Bool.false_ne_true (b.2.2.2.mp h))⟩

theorem allReturns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (v w : W) (x y : Room)
    (u : Executes step ((service m false).append v) (src m) x)
    (t : Executes step ((service m true).append w) (src m) y)
    (p : calibration gTwo (charge ((service m false).append v)) < 6)
    (q : calibration gTwo (charge ((service m true).append w)) < 6) :
    cls C x ≠ cls C y :=
  separates C hc x y ((retained C hc hr m false v x u p false).mpr rfl)
    (fun h => Bool.false_ne_true ((retained C hc hr m true w y t q false).mp h))

end Seeker.Request274
