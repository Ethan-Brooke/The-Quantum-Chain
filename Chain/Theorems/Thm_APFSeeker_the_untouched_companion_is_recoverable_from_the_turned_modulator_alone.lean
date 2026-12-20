/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_the_untouched_companion_is_recoverable_from_the_turned_modulator_alone
title: One raw modulator determines the complete companion at lower contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: One raw modulator determines the complete companion at lower contact. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_original_modulator_recovers_its_entire_input_from_a_single_knock

set_option autoImplicit false

namespace Seeker.Reference252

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
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)

theorem captureCells (s : Room) :
    (secondOf (captured s).2).2 = (firstOf (captured s).2).2 ∧
    (secondOf (captured s).2).1 = (fun _ => Form.cross ((firstOf (captured s).2).1 0)) := by
  constructor
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    rfl

theorem outside (r : Ring) : r.1 = (beforeKnock r).1 := rfl

theorem originalCells (m : Memory) :
    (firstOf (runWire twoModulators.dims catchWire m)).2 = (firstOf m).2 := by
  funext j
  fin_cases j <;> rfl

theorem earlierRing (s : Room) :
    beforeKnock (localRing s) = firstOf (captured s).2 ∧
    (beforeKnock (localRing s)).2 = (firstOf (Return.settled s).2).2 ∧
    partnerOf (localRing s) = secondOf (startRow s).2 := by
  obtain ⟨p,q⟩ := nativeEarlier (captured s)
  have u : beforeKnock (localRing s) = firstOf (captured s).2 := p
  have k : (localRing s).1 0 = (firstOf (captured s).2).1 0 :=
    congrFun ((outside (localRing s)).trans (congrArg Prod.fst u)) 0
  obtain ⟨r,t⟩ := captureCells s
  refine ⟨u,?_,?_⟩
  · exact (congrArg Prod.snd u).trans (originalCells (Return.settled s).2)
  · change partnerOf (localRing s) = secondOf (after 0 (captured s)).2
    rw [q,partnerOf,u,k]
    exact Prod.ext t.symm r.symm

theorem bothParts (m n : Memory) (a : firstOf m = firstOf n) (b : secondOf m = secondOf n) :
    m = n := by
  apply Prod.ext
  · funext j
    fin_cases j
    · exact congrFun (congrArg Prod.fst a) 0
    · exact congrFun (congrArg Prod.fst b) 0
  · funext j
    have l := congrArg Prod.snd a
    have r := congrArg Prod.snd b
    fin_cases j
    · exact congrFun l 0
    · exact congrFun l 1
    · exact congrFun l 2
    · exact congrFun l 3
    · exact congrFun l 4
    · exact congrFun l 5
    · exact congrFun l 6
    · exact congrFun l 7
    · exact congrFun l 8
    · exact congrFun r 0
    · exact congrFun r 1
    · exact congrFun r 2
    · exact congrFun r 3
    · exact congrFun r 4
    · exact congrFun r 5
    · exact congrFun r 6
    · exact congrFun r 7
    · exact congrFun r 8

theorem enoughForBoth (s t : Room) :
    localRing s = localRing t ↔ (startRow s).2 = (startRow t).2 := by
  refine ⟨fun a => bothParts _ _ a ?_,fun b => congrArg firstOf b⟩
  exact (earlierRing s).2.2.symm.trans
    ((congrArg partnerOf a).trans (earlierRing t).2.2)

end Seeker.Reference252
