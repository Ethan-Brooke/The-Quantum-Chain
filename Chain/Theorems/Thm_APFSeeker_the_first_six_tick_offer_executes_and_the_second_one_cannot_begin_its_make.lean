/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_first_six_tick_offer_executes_and_the_second_one_cannot_begin_its_make
title: The two literal preparation words have one executable member at the reached cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The two literal preparation words have one executable member at the reached cut. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_six_tick_filter_excludes_the_second_offer_at_every_site
import Theorems.Thm_APFSeeker_the_repeated_first_filter_computes_the_same_home_row_from_its_slice
import Theorems.Thm_APFSeeker_the_projected_packet_opens_the_first_filter_and_both_home_captures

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

theorem go (m : Memory) (q : Bool) :
    Executes step (firstPick q) (stem m) (grab q (stem m)) := by
  obtain ⟨nz,light,_⟩ := number (reference m) q
  have e := Request274.filterRun (stem m) (by
    rw [row,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact nz)
  have pick : runs (pickup q) (crossed (stem m)) := by
    change gainPair q ((crossed (stem m)).1.2 site site) ≠ zeroJ
    rw [atHome]
    exact light
  exact (executes_append step _ _ _ _).mpr ⟨_,e,_,⟨pick,rfl⟩,rfl⟩

theorem onlyOne (m : Memory) (b : Bool) :
    (∃ z, Executes step (seedWord b) (stem m) z) ↔ b = true := by
  cases b
  · exact iff_of_false (fun ⟨z,h⟩ => denied m z h) (by decide)
  · exact iff_of_true ⟨_,go m true⟩ rfl

theorem stepBack (m : Memory) :
    (∀ i, (stem m).1.1 (bit i) = false) ∧
    (∀ b, Executes step (seedWord b) (base m) (planted b (base m))) ∧
    Executes step carry (base m) (stem m) ∧
    (∀ b, (∃ z, Executes step (seedWord b) (stem m) z) ↔ b = true) :=
  ⟨off m,Request274.seedRun m,(Witness271.physical m true).2.2.1,onlyOne m⟩

end Seeker.Prepare275
