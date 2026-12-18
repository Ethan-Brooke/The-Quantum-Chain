/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_any_word_that_needs_the_earlier_entry_must_read_it_before_making_it
title: A native word loses execution on the cheaper room precisely at a first parallel read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: A native word loses execution on the cheaper room precisely at a first parallel read. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_only_an_actual_parallel_read_can_require_the_missing_book_entry_in_one_step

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

theorem viable {g h j : Ctx} (f : Fr g h) (w : Word Fr h j) (x : St g) :
    (∃ z, Executes step (.cons f w) x z) ↔ runs f x ∧ ∃ z, Executes step w (act f x) z := by
  constructor
  · rintro ⟨z,_,⟨ok,rfl⟩,en⟩
    exact ⟨ok,z,en⟩
  · rintro ⟨ok,z,e⟩
    exact ⟨z,_,⟨ok,rfl⟩,e⟩

theorem every {g h : Ctx} (w : Word Fr g h) :
    ∀ x y : St g, differing x y →
    ((∃ z, Executes step w y z) ↔ (∃ z, Executes step w x z) ∧ ¬requiresOld w) := by
  induction w with
  | nil => exact fun x y _ => iff_of_true ⟨y,rfl⟩ ⟨⟨x,rfl⟩,not_false⟩
  | @cons g h j f w ih =>
    intro x y d
    rw [viable,viable,requiresOld]
    have r := (move f x y d).1
    by_cases yes : runs f y
    · have ok := r.mp yes
      obtain ⟨same,diff⟩ := delta f x y d ok.1 yes
      by_cases p : uses f
      · rw [same p]
        simp [yes,ok.1,ok.2,p]
      · rw [ih _ _ (diff p)]
        simp [yes,ok.1,ok.2,p]
    · have bad := mt r.mpr yes
      tauto

end Seeker.Prepare275
