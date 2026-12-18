/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_only_the_domain_requirement_forces_an_early_read_on_the_two_receivers
title: The distinguishing requirement is success on the early room and failure on the blank room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The distinguishing requirement is success on the early room and failure on the blank room. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_typed_word_has_a_version_skipping_just_the_early_reads
import Theorems.Thm_APFSeeker_the_early_reads_test_the_old_entry_and_do_nothing_else
import Theorems.Thm_APFSeeker_the_same_record_is_paid_after_skipping_reads_before_a_remake

set_option autoImplicit false

namespace Seeker.Before276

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
open Seeker.Prepare275 (reads uses requiresOld finishAt trial bill historyAt gap respects
  identical early late criterion reunite)
open Seeker.Prepare275 (amount full final)

theorem separate (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    (w : Word Fr gTwo g) (h : InClass C gTwo (src m) ⟨g,runFrom m true w⟩) :
    (¬ InClass C gTwo (src m) ⟨g,runFrom m false w⟩) ↔ requiresOld w := by
  exact (not_congr (criterion C hc m w h)).trans not_not

theorem transfer (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    (v : Word Fr gTwo g) (p : remakes v) (n : ¬requiresOld v) (z : St g)
    (e : Executes step (runFrom m true v) (src m) z) :
    Executes step (runFrom m false v) (src m) z ∧
      charge (runFrom m true v) = charge (runFrom m false v) := by
  have a := historyAt C hc m true
  have b := historyAt C hc m false
  have x := (Start256.splitAfter a.1 v z).mp e
  obtain ⟨y,r⟩ := (Prepare275.every v _ _ (gap C hc m)).mpr ⟨⟨_,x⟩,n⟩
  have same := reunite C hc m v x r
  have eq := same.1.mpr (writesKey v p)
  subst y
  refine ⟨(Start256.splitAfter b.1 _ _).mpr r,?_⟩
  unfold runFrom
  rw [charge_append,charge_append,a.2.2.1,b.2.2.1]
  exact same.2.mp rfl

end Seeker.Before276
