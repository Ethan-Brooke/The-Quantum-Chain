/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_active_marks_and_both_comparisons_see_only_the_receiving_slice
title: Mark capture and both row comparisons transfer from the receiving slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Mark capture and both row comparisons transfer from the receiving slice. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoArrivalTimesInOneUnprojectedSource

set_option autoImplicit false

namespace Seeker.Arrival255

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
open APFPaper6.TwoWaysGrid (zeroJ tickFirst tickSecond swapJ)
open Seeker.FieldLap130 (afterLap)
open Seeker.Source241 (written)
open Seeker.Raw243 (resetRun)
open Seeker.Match128 (six)
open Seeker.Run128 (sixRun)
open APFOne.TurnWriter (writer)

theorem markPath {x y s t : Room} {w : W} (h : agreesHere x y)
    (p : paidRun w x s) (q : paidRun w y t) : agreesHere s t := by
  have a := p.2.2
  have b := q.2.2
  exact ⟨(congrArg Prod.fst a).trans (h.1.trans (congrArg Prod.fst b).symm),
    (congrArg (fun z => z.2 site) a).trans (h.2.1.trans (congrArg (fun z => z.2 site) b).symm),
    (First224.separate _ p.1 q.1).1 h.2.2⟩

theorem readHere {s t : Room} (h : agreesHere s t) (p : V3) :
    Agree (0,0) site p s ↔ Agree (0,0) site p t := by
  unfold Agree
  rw [h.2.1,h.2.2]

theorem comparison {x y : Room} (h : agreesHere x y) :
    agreesHere (startRow x) (startRow y) ∧ agreesHere (endRow x) (endRow y) ∧
    (Agree (0,0) site bottom (startRow x) ↔ Agree (0,0) site bottom (startRow y)) ∧
    (high x ↔ high y) ∧ earlierSign x.1.2 = earlierSign y.1.2 := by
  have p := markPath h (east x).1 (east y).1
  have q := markPath h (Contact249.path x) (Contact249.path y)
  exact ⟨p,q,readHere p _,readHere q _,by unfold earlierSign; rw [h.2.1]⟩

theorem comparisonAtCut {x : Room} {m : Memory} {i : Bool} (h : agreesHere x (cutAt m i)) :
    Agree (0,0) site bottom (startRow x) ∧ earlierSign x.1.2 = i ∧ (high x ↔ high (cutAt m i)) := by
  obtain ⟨_,_,q,r,e⟩ := comparison h
  exact ⟨q.mpr (low m i),e.trans (Source254.priorSign (Source254.selfCut m i)),r⟩

end Seeker.Arrival255
