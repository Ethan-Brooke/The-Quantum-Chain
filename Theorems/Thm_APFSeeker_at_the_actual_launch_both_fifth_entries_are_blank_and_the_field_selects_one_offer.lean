/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_at_the_actual_launch_both_fifth_entries_are_blank_and_the_field_selects_one_offer
title: Only one of the two earlier offers leads to an admitted service from the reached field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: Only one of the two earlier offers leads to an admitted service from the reached field. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_at_the_new_cut_keeps_the_entire_carried_task
import Theorems.Thm_APFSeeker_the_two_captures_have_different_whole_bills_with_one_unaltered_writer
import Theorems.Thm_APFSeeker_on_the_first_common_cut_both_complete_preparations_are_still_admitted

set_option autoImplicit false

namespace Seeker.Prepare275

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
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)

theorem historyAt (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q : Bool) :
    history C (respects C hc) (src m) (trial m q) (finishAt m q) (bill q) (amount q) := by
  have t := (serve C hc (respects C hc) m q).2.1
  have en : Executes step (trial m q) (src m) (finishAt m q) :=
    (executes_append step _ _ _ _).mpr ⟨_,(merge m q).1,t.1⟩
  have pay := keysTrial C hc (respects C hc) m q
  exact ⟨en,t.2.1,pay,Relative225.price C _ _ _ en _ pay _ (price q)⟩

theorem offered (C : NNReal) (hc : 1 ≤ C) (m : Memory) (b : Bool) :
    InClass C gTwo (src m) ⟨gTwo,offer m b⟩ ↔ b = true ∧ 5 ≤ cap C gTwo := by
  cases b
  · refine iff_of_false ?_ (by simp)
    intro h
    obtain ⟨z,e⟩ := h.1
    obtain ⟨_,p,_⟩ := (executes_append step _ Coupling.trial _ _).mp e
    obtain ⟨y,q,_⟩ := (executes_append step _ carry _ _).mp p
    exact denied m y ((Start256.splitAfter (Witness271.physical m true).2.2.2.2.2
      (seedWord false) y).mp q)
  · exact (historyAt C hc m true).2.2.2.2.1.trans (and_iff_right rfl).symm

theorem lights (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q i : Bool) :
    (finishAt m q).1.1 slot = true ∧
    ((finishAt m q).1.1 (bit i) = true ↔ q = true ∧ i = true) := by
  have en := (historyAt C hc m q).1
  have absent : (src m).1.1 (bit i) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have e := (First224.bookLaw _ (Home263.toLaunch m true true) (bit i)).mpr (Or.inl h)
    exact Bool.false_ne_true ((Request274.absent m i).symm.trans e)
  rw [First224.bookLaw _ en,First224.bookLaw _ en,absent,keysTrial C hc (respects C hc),
    bill,paid,four,show keys = resource gTwo (pKeepTwo site).val from rfl,
    ServingMotion.original_records]
  exact ⟨Or.inr (by cases q <;> decide),by cases q <;> cases i <;> decide⟩

end Seeker.Prepare275
