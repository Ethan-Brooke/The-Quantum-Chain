/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_early_reads_test_the_old_entry_and_do_nothing_else
title: The exact execution domain of every omitted read is the old parallel bit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The exact execution domain of every omitted read is the old parallel bit. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_parallel_contact_is_exactly_a_read_or_a_make_at_that_key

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

theorem oneStep {g h k : Ctx} (f : Fr g h) (w : Word Fr h k) (x : St g) (z : St k) :
    Executes step (.cons f w) x z ↔ runs f x ∧ Executes step w (act f x) z := by
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,en⟩
    exact ⟨ok,en⟩
  · rintro ⟨ok,e⟩
    exact ⟨_,⟨ok,rfl⟩,e⟩

theorem factor {g k : Ctx} {w v : Word Fr g k} (t : Skip w v) :
    ∀ (x : St g) (z : St k), Executes step w x z ↔
      Executes step v x z ∧ (requiresOld w → x.1.1 parallelKey = true) := by
  induction t with
  | nil => intro x z; simp [requiresOld]
  | drop f r _ ih =>
    intro x z
    obtain ⟨run,eq,_⟩ := readFacts f r x
    rw [oneStep,run,eq,ih,requiresOld]
    tauto
  | keep f n _ ih =>
    intro x z
    have nr : ¬reads f := fun r => n ((contacts f).mpr (Or.inl r))
    rw [oneStep,oneStep f,ih,requiresOld]
    by_cases h : runs f x
    · have bit := First224.bookStep f x h parallelKey
      have miss := n
      unfold Prepare275.uses at miss
      rw [or_iff_left miss] at bit
      rw [bit]
      tauto
    · simp [h]
  | stop f w p =>
    intro x z
    have nr : ¬reads f := fun r => exclusive f r p
    have u := (contacts f).mpr (Or.inr p)
    simp [requiresOld,nr,u]

end Seeker.Before276
