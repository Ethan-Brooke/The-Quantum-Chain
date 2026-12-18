/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_original_trial_realizes_every_relative_turn_and_only_one_keeps_the_copy
title: The original admitting history distinguishes a separately addressable ring from an internal reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The original admitting history distinguishes a separately addressable ring from an internal reference. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_shared_and_single_knock_history_reads_as_the_existing_strip_run
import Theorems.Thm_APFSeeker_two_rounds_turn_both_outputs_and_a_single_side_crossing_fails_the_common_turn
import Theorems.Thm_APFSeeker_the_two_knocks_preserve_the_entire_first_modulator_and_reverse_the_second
import Theorems.Thm_APFSeeker_agreement_of_the_two_rings_is_exactly_equality_of_their_individual_turn_counts_modulo_four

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
theorem named251 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i)) :
    let z := copiedStart (cutAt m i)
    let k := w.append onset
    Executes step k x z ∧ stable z ∧ linked z ∧
    paidRun otherTwice z (delayed z) ∧ charge otherTwice = {inrE gTwo 1} ∧
    firstOf (delayed z).2 = firstOf z.2 ∧
    rawPair (delayed z) = sRun [.knock 1,.knock 1] (rawPair z) ∧
    rawPair (delayed z) 0 = rawPair z 0 ∧ rawPair (delayed z) 1 = -rawPair z 1 ∧
    ¬linked (delayed z) ∧
    leg C hr x k z.2 i ∧ leg C hr x (w.append (onset.append otherTwice)) (delayed z).2 i ∧
    (high z ↔ ¬ high (delayed z)) := by
  intro z k
  obtain ⟨e,h,c,p,b,d,r⟩ := fromOneCopy C hc hr a
  obtain ⟨_,_,f,l,t,q,u,v,j⟩ := independent z h
  have eq : reading z 1 = reading z 0 := congrArg readD c
  refine ⟨e,h,eq,p,j,f,q,u,v,?_,b,d,r⟩
  unfold linked
  rw [l,t,eq]
  exact (show ∀ y : D, rev y ≠ y by decide +kernel) _

theorem everyList (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool} (a : Executes step w x (cutAt m i))
    (xs : List Move) :
    let z := copiedStart (cutAt m i)
    let u := (w.append onset).append (word xs)
    let p := packetAt (frameGain (position xs (reading z 0)) i) i
    ∃ t, Executes step (w.append onset) x z ∧ linked z ∧
      Executes step (word xs) z t ∧ stable t ∧ rawPair t = sRun (stripWord xs) (rawPair z) ∧
      (linked t ↔ xs.count (some 0) % 4 = xs.count (some 1) % 4) ∧
      (Agree (0,0) site bottom (startRow t) → (linked t ↔ xs.count (some 1) % 4 = 0)) ∧
      full C hr t p ∧ InClass C gTwo x ⟨gTwo,u⟩ ∧
      InClass C gTwo x ⟨gTwo,u.append service⟩ ∧
      history C hr x (u.append service) (ready (launch p)) keys 3 := by
  intro z u p
  obtain ⟨e,h,l,_⟩ := named251 C hc hr a
  obtain ⟨t,b,g⟩ := Ancestry250.traverse xs (seed m i)
  have charted : chart i (position xs (reading z 0)) (xs.count (some 0)) (xs.count (some 1)) t := by
    simp only [Nat.zero_add] at g
    exact g
  have whole : Executes step u x t := (executes_append step _ _ _ _).mpr ⟨z,e,b⟩
  obtain ⟨st,v⟩ := allKnocks xs h b
  exact ⟨t,e,l,b,st,v,sameResidue charted,calibratedLink charted,priceAll C hc hr charted whole⟩

end Seeker.Side251
