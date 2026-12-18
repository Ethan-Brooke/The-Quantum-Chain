/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_upper_test_works_after_rereading_and_fails_after_remaking
title: The upper first side survives the reread and is absent after the remake
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The upper first side survives the reread and is absent after the remake. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheUpperTestBeforeClosingTheTwoContacts

set_option autoImplicit false

namespace Seeker.Choice273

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
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

open TwoWaysGrid (openFirstAt madeSecondF madeFirstF)

theorem top (r : RingTest.D) (e : Bool) :
    let F := Fork240.mix (outputField (back (inlet r e)))
    TwoWays.firstOpen true (TwoWays.gainSecond false (F (pos true) (pos false))) := by
  dsimp only [outputField]
  rw [(Fork240.mixedLaw _ _ _ _).2.1]
  simp only [TwoWays.firstOpen]
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> decide +kernel

theorem gone (s : St both) : ¬ runs (takeSide true true) (atSecond s true) := by
  change ¬ openFirstAt (pos true) true
    (madeSecondF (pos false) false (madeFirstF (pos false) false s.1.2))
  rintro ⟨q,h⟩
  by_cases w : q = pos false <;>
    simp [madeSecondF,madeFirstF,w,show pos true ≠ pos false by decide,
      TwoWays.gainSecond,TwoWays.firstOpen,MarkWorld.partOn,zeroJ] at h

theorem still (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    runs (takeSide true true) (atSecond (cut m e) false) := by
  obtain ⟨_,_,_,_,out⟩ := serves C hc hr m e
  have fld : (cut m e).1.2 = Fork240.mix (outputField (back (inlet (reference m) e))) :=
    congrArg Fork240.mix out
  change openFirstAt (pos true) true (madeSecondF (pos false) false (cut m e).1.2)
  refine ⟨pos false,?_⟩
  rw [fld]
  simpa only [madeSecondF,if_true] using top (reference m) e

end Seeker.Choice273
