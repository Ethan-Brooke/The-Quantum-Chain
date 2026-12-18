/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_one_knock_of_the_original_wire_is_one_round_of_the_two_sides
title: The actual selected B06 wire implements the two-sided re-entry on exactly one held ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The actual selected B06 wire implements the two-sided re-entry on exactly one held ring. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoOutputsOfOneRingAndTwoRingsOfOneRoom

set_option autoImplicit false

namespace Seeker.Side251

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
theorem markStep (d : D) :
    sides (J d) = reEnteringMark.step (sides d) := by
  funext j
  exact (show ∀ x : D, ∀ k : Fin 2, sides (J x) k = reEnteringMark.step (sides x) k by
    decide +kernel) d j

theorem turnReading (d : D) : output (J d) = StripForm.round (output d) :=
  (show ∀ x : D, output (J x) = StripForm.round (output x) by decide +kernel) d

theorem nativeRound (s : Room) (h : stable s) (k : Fin 2) :
    paidRun (nativeWord k) s (after k s) ∧ stable (after k s) ∧
    sides (reading (after k s) k) = reEnteringMark.step (sides (reading s k)) ∧
    rawPair (after k s) = sMove (.knock k) (rawPair s) := by
  have a : reading (after k s) k = J (reading s k) := actualTurn k _ (h k)
  refine ⟨hitOne k s,heldAfter k _ h,(congrArg sides a).trans (markStep _),?_⟩
  funext j
  rw [sMove]
  by_cases eq : j = k
  · subst j
    rw [Function.update_self]
    exact (congrArg output a).trans (turnReading _)
  · rw [Function.update_of_ne eq]
    exact congrArg output (Raw243.unselected k j s.2 eq)

theorem bothRound (s : Room) (h : stable s) :
    Executes step coupled s (nextBoth s) ∧ stable (nextBoth s) ∧
    rawPair (nextBoth s) = sRun [.knock 0,.knock 1] (rawPair s) := by
  obtain ⟨t,e,st,v,_⟩ := spinRun s h
  have a : t = nextBoth s := by
    rcases e with ⟨_,⟨_,rfl⟩,rfl⟩
    rfl
  subst t
  refine ⟨e,st,?_⟩
  funext k
  fin_cases k
  · have u : reading (nextBoth s) 0 = J (reading s 0) := congrArg Prod.fst v
    change rawPair (nextBoth s) 0 = _
    simp only [sRun,sMove,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact (congrArg output u).trans (turnReading _)
  · have u : reading (nextBoth s) 1 = J (reading s 1) := congrArg (fun p => p.2.1) v
    change rawPair (nextBoth s) 1 = _
    simp only [sRun,sMove]
    exact (congrArg output u).trans (turnReading _)

end Seeker.Side251
