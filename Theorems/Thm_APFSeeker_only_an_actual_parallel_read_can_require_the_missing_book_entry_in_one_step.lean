/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_only_an_actual_parallel_read_can_require_the_missing_book_entry_in_one_step
title: An absent parallel entry blocks exactly its own positive read in a single step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: An absent parallel entry blocks exactly its own positive read in a single step. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstUseOfTheEarlyParallelEntryInAContinuation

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

theorem move {g h : Ctx} (f : Fr g h) (x y : St g) (d : differing x y) :
    (runs f y ↔ runs f x ∧ ¬ reads f) ∧
    (act f x).1.2 = (act f y).1.2 ∧ (act f x).2 = (act f y).2 := by
  obtain ⟨grid,marks,onKey,offKey,others⟩ := d
  cases f with
  | marks a u =>
    refine ⟨?_,grid,congrArg (APFMark.Words.act u) marks⟩
    change APFMark.Words.runs u y.2 ↔ APFMark.Words.runs u x.2 ∧ ¬False
    simp [marks]
  | knockBoth a =>
    exact ⟨iff_of_true trivial ⟨trivial,not_false⟩,congrArg turnField grid,
      congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks⟩
  | @grid c c' m u =>
    cases u with
    | rd w p s =>
      refine ⟨?_,grid,marks⟩
      change y.1.1 (TiedGrid.wayRec w c p s) = true ↔
        x.1.1 (TiedGrid.wayRec w c p s) = true ∧ ¬False
      rw [others _ (by intro e; cases e)]
      simp
    | rdPair p t =>
      refine ⟨?_,grid,marks⟩
      change y.1.1 (TiedGrid.pairRec c p t) = true ↔
        x.1.1 (TiedGrid.pairRec c p t) = true ∧ TiedGrid.pairRec c p t ≠ parallelKey
      by_cases e : TiedGrid.pairRec c p t = parallelKey
      · simp [e,offKey]
      · simp [others _ e,e]
    | tick1 | tick2 | mk | mkPair =>
      simp [runs,act,TiedGrid.runs,TiedGrid.act,TiedGrid.made,TiedGrid.madePair,reads,grid,marks]

theorem delta {g h : Ctx} (f : Fr g h) (x y : St g) (d : differing x y)
    (rx : runs f x) (ry : runs f y) :
    (uses f → act f x = act f y) ∧ (¬uses f → differing (act f x) (act f y)) := by
  obtain ⟨hf,hm⟩ := (move f x y d).2
  obtain ⟨_,_,onKey,offKey,others⟩ := d
  have rest : ∀ k, k ≠ parallelKey → (act f x).1.1 k = (act f y).1.1 k := by
    intro k ne
    apply Bool.eq_iff_iff.mpr
    rw [First224.bookStep f x rx,First224.bookStep f y ry,others k ne]
  have xp := (First224.bookStep f x rx parallelKey).mpr (Or.inl onKey)
  constructor
  · intro p
    refine Prod.ext (Prod.ext ?_ hf) hm
    funext k
    by_cases e : k = parallelKey
    · subst k
      exact xp.trans ((First224.bookStep f y ry parallelKey).mpr (Or.inr p)).symm
    · exact rest k e
  · intro n
    refine ⟨hf,hm,xp,Bool.eq_false_iff.mpr ?_,rest⟩
    intro h
    exact n (((First224.bookStep f y ry parallelKey).mp h).resolve_left
      (by rw [offKey]; decide))

end Seeker.Prepare275
