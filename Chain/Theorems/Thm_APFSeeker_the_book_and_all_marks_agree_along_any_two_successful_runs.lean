/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_book_and_all_marks_agree_along_any_two_successful_runs
title: A common successful word preserves equal books and literal marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: A common successful word preserves equal books and literal marks. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheReachedChoiceAndCompletedObservations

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

theorem listed {g : Ctx} {x y : St g} (h : agree x y) :
    SignInputs.listed x = SignInputs.listed y := by
  funext f
  obtain ⟨f,(⟨j,rfl⟩|⟨j,rfl⟩)⟩ := f
  · cases j <;> exact congrFun h.1 _
  · obtain ⟨⟨_,_⟩,_⟩ := x
    obtain ⟨⟨_,_⟩,_⟩ := y
    obtain ⟨_,rfl⟩ := h
    rfl

theorem afterWord {g d : Ctx} {x y : St g} (h : agree x y)
    {w : Word Fr g d} {z t : St d} (a : Executes step w x z) (b : Executes step w y t) :
    agree z t := by
  refine ⟨?_,(First224.separate w a b).1 h.2⟩
  funext k
  exact Bool.eq_iff_iff.mpr ((First224.bookLaw w a k).trans
    ((or_congr (iff_of_eq (congrArg (· = true) (congrFun h.1 k))) Iff.rfl).trans
      (First224.bookLaw w b k).symm))

end Seeker.Choice273
