/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_the_two_clock_copies_execute_for_every_held_pair_at_the_original_price
title: Every canonical held pair admits both sign histories around the actual clock at whole cost three
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Every canonical held pair admits both sign histories around the actual clock at whole cost three. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_even_the_whole_mark_and_book_history_agrees_after_any_common_execution

set_option autoImplicit false

namespace Seeker.Source254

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
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting

theorem twoCopies (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) :
    ∃ x y : Room, x.2 = canonical97 d e ∧ x.2 = y.2 ∧ stable x ∧ stable y ∧
      x = cutAt x.2 true ∧ y = cutAt y.2 false ∧ ¬ fromOne C hr x y ∧
      ∀ n : ℕ,
        dial (along x (n+2)) = dial (along x n) ∧
        (along x (n+2)).2 = !(along x n).2 ∧ along x (n+4) = along x n ∧
        along x n = along y n ∧
        (ride n x).2 = (ride n y).2 ∧ earlierSign (ride n x).1.2 = true ∧
        earlierSign (ride n y).1.2 = false ∧ (high (ride n x) ↔ ¬ high (ride n y)) ∧
        (∀ K, Return.cls K (ride n x) = Return.cls K (ride n y)) ∧
        leg C hr x (turns n) (ride n x).2 true ∧ leg C hr y (turns n) (ride n y).2 false := by
  let m := canonical97 d e
  let x := cutAt m true
  have h : stable x := canonicalHeld d e true
  have a : x = cutAt x.2 true := selfCut m true
  obtain ⟨y,g,b,u,_,_,_,k,_⟩ := otherSource C hc hr h a
  refine ⟨x,y,rfl,u,h,g,a,b,k,?_⟩
  intro n
  obtain ⟨r,j,t,_⟩ := twist x true h a n
  obtain ⟨v,p,q,f,l,w⟩ := paired C hc hr h g a b u n
  have obs := nextObservation (hiddenField (priorPossible a) (priorPossible b) (congrArg bits u))
    (onTrial n x true h a).1 (onTrial n y false g b).1
  have z : along x n = along y n := congrArg (fun m => readD (context89 m 0)) v
  exact ⟨r,j,t,z,v,p,q,f,fun K => Quot.sound (profiles obs K),l,w⟩

end Seeker.Source254
