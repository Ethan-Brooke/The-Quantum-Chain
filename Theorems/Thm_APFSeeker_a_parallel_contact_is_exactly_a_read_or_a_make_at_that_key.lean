/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_a_parallel_contact_is_exactly_a_read_or_a_make_at_that_key
title: The actual key is used only by its read and its make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The actual key is used only by its read and its make. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_DeletingOnlyTheParallelReadsBeforeTheNextMake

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

theorem contacts {g h : Ctx} (f : Fr g h) : uses f ↔ reads f ∨ makes f := by
  cases f with
  | marks _ _ | knockBoth _ => simp [Prepare275.uses,keptFrag,inrE,reads,makes]
  | grid m u =>
    cases u <;> simp [Prepare275.uses,keptFrag,TiedGrid.kf,inlE,reads,makes,parallelKey,
      TiedGrid.wayRec,TiedGrid.pairRec] <;> grind

theorem exclusive {g h : Ctx} (f : Fr g h) : reads f → ¬ makes f := by
  cases f with
  | marks _ _ | knockBoth _ => simp [reads]
  | grid _ u => cases u <;> simp [reads,makes]

theorem atRead {g h : Ctx} (f : Fr g h) (r : reads f) : g = h := by
  cases f with
  | marks _ _ | knockBoth _ => cases r
  | grid _ u => cases u <;> first | rfl | cases r

theorem readInfo {g h : Ctx} (f : Fr g h) (r : reads f) (x : St g) :
    ∃ e : g = h, (runs f x ↔ x.1.1 parallelKey = true) ∧ act f x = (e ▸ x) ∧
      keptFrag gTwo g h f = {address} := by
  cases f with
  | marks _ _ | knockBoth _ => cases r
  | @grid c _ m u =>
    cases u with
    | rdPair p b =>
      change TiedGrid.pairRec c p b = parallelKey at r
      refine ⟨rfl,?_,rfl,?_⟩
      · change x.1.1 (TiedGrid.pairRec c p b) = true ↔ _
        rw [r]
      · simp [keptFrag,TiedGrid.kf,inlE,r,address]
    | _ => cases r

theorem readFacts {g : Ctx} (f : Fr g g) (r : reads f) (x : St g) :
    (runs f x ↔ x.1.1 parallelKey = true) ∧ act f x = x ∧
      keptFrag gTwo g g f = {address} := by
  obtain ⟨_,e⟩ := readInfo f r x
  exact e

end Seeker.Before276
