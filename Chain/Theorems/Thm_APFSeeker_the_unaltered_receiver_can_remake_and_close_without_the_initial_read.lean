/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_unaltered_receiver_can_remake_and_close_without_the_initial_read
title: The same served receiver can omit the preliminary parallel read while keeping the final one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The same served receiver can omit the preliminary parallel read while keeping the final one. Supplied world and the original typed continuation domain.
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

theorem later {g h k : Ctx} (w : Word Fr g h) (v : Word Fr h k) :
    remakes v → remakes (w.append v) := by
  induction w with
  | nil => exact id
  | cons f w ih => exact fun p => Or.inr (ih v p)

theorem literal :
    request true true = .cons parallelRead (request false true) ∧
    remakes (request false true) ∧ requiresOld (request true true) := by
  refine ⟨rfl,?_,Or.inl rfl⟩
  change remakes (hops.append (((front true).append close).append
    (returnFlight.append parallelTest)))
  apply later
  apply later
  apply later
  exact Or.inl rfl

theorem noGuard (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    history C (respects C hc) (src m) (full m true false true)
      (final m true true) (paid true) 5 := by
  obtain ⟨r,t⟩ := Prepare275.responseAt C hc m true true
  have en := (Prepare275.ask C hc m true false true _).mpr ⟨Or.inl rfl,r⟩
  have pay : charge (full m true false true) = paid true := by
    rw [Prepare275.cost C hc,bill,if_pos rfl,paid,Finset.insert_idem]
  exact ⟨en,t,pay,Relative225.price C _ _ _ en _ pay 5 (Request274.count true)⟩

theorem plain (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    ¬ requiresOld (request false true) := by
  have e := (Start256.splitAfter (historyAt C hc m false).1 _ _).mp (late C hc m true).1
  exact ((Prepare275.every _ _ _ (gap C hc m)).mp ⟨_,e⟩).2

end Seeker.Before276
