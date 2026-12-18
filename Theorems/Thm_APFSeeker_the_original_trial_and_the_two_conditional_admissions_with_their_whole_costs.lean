/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_original_trial_and_the_two_conditional_admissions_with_their_whole_costs
title: The actual entry selects a unique positive request under either capacity regime
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The actual entry selects a unique positive request under either capacity regime. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_offer_runs_at_five_or_six_according_to_the_actual_earlier_key
import Theorems.Thm_APFSeeker_one_of_two_positive_reads_succeeds_before_the_first_action_is_taken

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

open Seeker.Match128 (six)

theorem guardRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    (∃ z, Executes step (whole m b true i) (src m) z) ↔ i = b := by
  have start := (prefixRun C hc hr m b).1
  have k := (completed C hc hr m b i).1
  change (∃ z, Executes step ((service m b).append ((approach i).append (response i))) _ z) ↔ _
  simp only [Start256.splitAfter start,readBefore C hc hr]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,k⟩⟩

theorem guardIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    InClass C gTwo (src m) ⟨gTwo,whole m b true i⟩ ↔ i = b ∧ 5 ≤ cap C gTwo := by
  change ((∃ z, Executes step (whole m b true i) (src m) z) ∧
    calibration gTwo (charge (whole m b true i)) ≤ _) ↔ _
  rw [guardRun C hc hr,allKeys C hc hr,price,size]
  by_cases h : i = b <;> simp [h]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    let x := gate m b
    let y := served m b
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    history C hr (src m) (service m b) y (paid b) 5 ∧
    history C hr (src m) (whole m b true b) (target y b) (paid b) 5 := by
  intro x y
  obtain ⟨j,k,l,_⟩ := Witness271.fourService C hc hr m true
  obtain ⟨a,t,c,_⟩ := serve C hc hr m b
  have q := prefixRun C hc hr m b
  have z := completed C hc hr m b b
  have en : Executes step (whole m b true b) (src m) (target y b) :=
    (executes_append step _ _ _ _).mpr ⟨_,q.1,
      (readBefore C hc hr m b b (response b) _).mpr ⟨rfl,z.1⟩⟩
  have pay : charge (whole m b true b) = paid b := by
    rw [allKeys C hc hr,unionKeys,paid,Finset.insert_idem]
  exact ⟨j,k,l,a,t,c,q,en,z.2.2.1,pay,Relative225.price C _ _ _ en _ pay 5 (count b)⟩

end Seeker.Request274
