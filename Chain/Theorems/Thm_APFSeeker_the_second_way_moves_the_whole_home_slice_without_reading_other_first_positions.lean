/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_second_way_moves_the_whole_home_slice_without_reading_other_first_positions
title: The second-way lap and original six ticks preserve equality of the entire receiving slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: The second-way lap and original six ticks preserve equality of the entire receiving slice. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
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

theorem onSecond (a : Fin 3) {F G : JField} (h : F site = G site) :
    tickSecond a F site = tickSecond a G site := by
  funext q
  simp only [tickSecond,h]

theorem onLap {s t : Room} (h : agreesHere s t) :
    agreesHere (afterLap false s) (afterLap false t) :=
  ⟨h.1,onSecond 0 (onSecond 2 (onSecond 1 h.2.1)),h.2.2⟩

theorem onSix {s t : Room} (h : agreesHere s t) : agreesHere (six s) (six t) :=
  onLap (onLap h)

theorem focusFrom {s t b : Room} (h : agreesHere s t)
    (e : Executes step focusWord t b) :
    ∃ a, Executes step focusWord s a ∧ agreesHere a b := by
  obtain ⟨_,r,l⟩ := (executes_append step reset (FieldLap130.lap false) t b).mp e
  have z := (Origin248.endOf _ r).symm.trans (Origin248.endOf _ (resetRun t).1)
  subst_vars
  have p := FieldLap130.run false (t.1,Pair083.named83)
  have k := (Origin248.endOf _ l).symm.trans (Origin248.endOf _ p)
  subst b
  refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(resetRun s).1,FieldLap130.run false _⟩,?_⟩
  exact onLap ⟨h.1,h.2.1,rfl⟩

end Seeker.Arrival255
