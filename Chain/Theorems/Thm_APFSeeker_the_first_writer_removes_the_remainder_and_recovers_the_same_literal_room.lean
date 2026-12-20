/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_first_writer_removes_the_remainder_and_recovers_the_same_literal_room
title: The original first writer produces the same literal room and preserves admission and the carried task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: The original first writer produces the same literal room and preserves admission and the carried task. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_way_moves_the_whole_home_slice_without_reading_other_first_positions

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

theorem writeHere {a b z : Room} (h : agreesHere a b)
    (go : step gTwo gTwo (writer site) b z) :
    step gTwo gTwo (writer site) a z := by
  rw [WriterBoundary.writer_rule] at go ⊢
  rw [h.1,h.2.1,h.2.2]
  exact go

theorem postHere {a b : Room} (h : agreesHere a b)
    (go : step gTwo gTwo (writer site) (six b) (written b)) :
    written a = written b ∧ ready a = ready b ∧
    step gTwo gTwo (writer site) (six a) (written a) := by
  have e := writeHere (onSix h) go
  have p : written a = written b := e.2.symm
  exact ⟨p,congrArg ServingMotion.finish p,by rw [p]; exact e⟩

theorem serveHere {a b : Room} (h : agreesHere a b)
    (go : Executes step Coupling.trial b (ready b)) :
    Executes step Coupling.trial a (ready b) := by
  obtain ⟨t,first,w,k,r⟩ := (executes_append step Coupling.motion
    (TurnWriter.writeServe site) b (ready b)).mp go
  have e := (Origin248.endOf _ first).symm.trans (Origin248.endOf _ (sixRun b))
  subst t
  exact (executes_append step Coupling.motion (TurnWriter.writeServe site) a (ready b)).mpr
    ⟨_,sixRun a,w,writeHere (onSix h) k,r⟩

theorem recovery (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {a b : Room} (h : agreesHere a b) (q : reaches C hr b) :
    reaches C hr a ∧ written a = written b ∧ ready a = ready b := by
  have run := serveHere h q.2.1.1
  obtain ⟨e,f,r⟩ := postHere h q.2.2.1
  have k := q.2.1.2.2.1
  have hist : history C hr a Coupling.trial (ready b) keys 3 :=
    ⟨run,q.2.1.2.1,k,Relative225.price C _ _ _ run _ k _ Fork240.basic⟩
  have mem : InClass C gTwo a sameWord.val :=
    hist.2.2.2.2.1.mpr (Fork240.capacity C hc)
  exact ⟨⟨mem,by rw [f]; exact hist,r,(congrArg (Return.cls C) e).trans q.2.2.2⟩,e,f⟩

end Seeker.Arrival255
