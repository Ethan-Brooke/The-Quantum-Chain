/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_repeated_first_filter_computes_the_same_home_row_from_its_slice
title: The repeated first filter uses the exact home slice with the remaining field present
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The repeated first filter uses the exact home slice with the remaining field present. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoEarlierOffersAtTheReachedFirstFilter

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

theorem row (m : Memory) :
    (stem m).1.2 site = onlyAtJ site site (back (packet (reference m))) site :=
  (Witness271.physical m true).2.2.2.2.1

theorem onSlice (x : Room) (j : Joint2)
    (h : x.1.2 site = onlyAtJ site site j site) :
    (crossed x).1.2 site site = back j := by
  rw [Witness271.crossingField,Witness271.filterSlice x.1.2 j h,Witness271.homeReturn,
    onlyAtJ,if_pos ⟨rfl,rfl⟩]

theorem atHome (m : Memory) :
    (crossed (stem m)).1.2 site site = back (back (packet (reference m))) :=
  onSlice _ _ (row m)

theorem point (m : Memory) (q : Bool) :
    (grab q (stem m)).1.2 = onlyAtJ site site (lifted q (packet (reference m))) := by
  change TwoWaysGrid.madePairF site q (crossed (stem m)).1.2 = _
  rw [TwoWaysGrid.madePairF,atHome]
  rfl

theorem off (m : Memory) (i : Bool) : (stem m).1.1 (bit i) = false := by
  have en : Executes step carry (base m) (stem m) := (Witness271.physical m true).2.2.1
  apply Bool.eq_false_iff.mpr
  intro h
  rw [First224.bookLaw _ en,Request274.absent,Request274.one] at h
  exact (by cases i <;> decide : ¬ (false = true ∨ (Sum.inl (bit i) : Rec gTwo) ∈ ({Sum.inl slot} : Finset (Rec gTwo)))) h

end Seeker.Prepare275
