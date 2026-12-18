/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_the_same_B06_trial_can_use_a_mark_expression_to_match_the_incoming_sign
title: Exact original trial for a single conditional mark operation without a new address or a second controller
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: Exact original trial for a single conditional mark operation without a new address or a second controller. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_ring_can_take_the_earlier_heading_or_its_reverse_without_touching_the_first_ring
import Theorems.Thm_APFSeeker_the_only_new_condition_after_lower_calibration_is_the_sign_on_each_initial_mark_pattern

set_option autoImplicit false

namespace Seeker.Origins253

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
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)

theorem conditionalTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool}
    (ex : Executes step w x (cutAt m i)) (h : stable (cutAt m i)) (e : Expr) :
    let s := cutAt m i
    let u := useWire (arrange e)
    let z := changed (arrange e) s
    let p := packetAt (gainFor m i) i
    Executes step u s z ∧ z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ firstOf z.2 = firstOf s.2 ∧
    stable z ∧ (view z).2.1 = aim (view s).1 (bitRead m e) ∧
    z = cutAt z.2 i ∧ saved (localRing z) = bitRead m e ∧
    (high z ↔ bitRead m e = earlierSign x.1.2) ∧
    leg C hr x (w.append u) z.2 i ∧
    history C hr x ((w.append u).append service) (ready (launch p)) keys 3 := by
  intro s u z p
  obtain ⟨st,d,t,a⟩ := orientation s e h
  have f : paidRun u s z := ⟨(wireRun (arrange e) s).1,(wireRun (arrange e) s).2,rfl⟩
  obtain ⟨eq,l,k,v,r⟩ := costedOrder C hc hr ex f d
  exact ⟨f.1,rfl,(untouched e m).1,(untouched e m).2,st,a,eq,k.trans t,
    v.trans (iff_of_eq (congrArg (· = earlierSign x.1.2) t)),l,r⟩

theorem matching (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {w : W} {m : Memory} {i : Bool}
    (ex : Executes step w x (cutAt m i)) (h : stable (cutAt m i)) {e : Expr}
    (a : bitRead m e = earlierSign x.1.2) :
    bothRun C hr x (w.append (useWire (arrange e))) := by
  obtain ⟨_,_,_,_,_,_,eq,b,t,l,_⟩ := conditionalTrial C hc hr ex h e
  refine ⟨_,_,l,?_,?_⟩
  · exact (congrArg (fun z => saved (localRing z)) eq.symm).trans (b.trans a)
  · exact (congrArg high eq).to_iff.mp (t.mpr a)

end Seeker.Origins253
