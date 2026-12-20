/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_two_remote_rows_supply_an_arbitrary_second_home_slice_after_three_ticks
title: Three actual ticks bring both incoming rows to the receiver without rescaling
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Three actual ticks bring both incoming rows to the receiver without rescaling. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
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

theorem atOnce (x y : Room) : agreesHere (together x y) x := by
  refine ⟨rfl,?_,rfl⟩
  funext q
  change loadField (x.1.2 site) (y.1.2 site) site q = _
  rw [loadField,if_pos rfl]

theorem send (a b : V3 → Joint2) (q : V3) :
    tickFirst 0 (tickFirst 2 (tickFirst 1 (loadField a b))) site q = b q := by
  have westRow (l : V3) (hl : l = bottom) :
      loadField a b l q = ((b q).1,zeroJ.2) := by
    subst l
    rw [loadField,if_neg (by decide),if_pos rfl]
  have eastRow (l : V3) (hl : l = rightSource) :
      loadField a b l q = ((b q).2,zeroJ.2) := by
    subst l
    rw [loadField,if_neg (by decide),if_neg (by decide),if_pos rfl]
  simp only [tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay]
  simp only [westRow _ (by rfl : MarkGrid.behind 1 (MarkGrid.behind 2 (MarkGrid.behind 0 site)) = bottom),
    eastRow _ (by rfl : MarkGrid.behind 1 (MarkGrid.behind 2 (MarkGrid.ahead 0 site)) = rightSource)]
  simp only [loadField,site,bottom,rightSource,MarkGrid.behind,MarkGrid.ahead,zeroJ]
  norm_num [V3.mk.injEq]

theorem atThree (x y : Room) (b : x.1.1 = y.1.1) (m : x.2 = y.2) :
    Executes step delay (together x y) (later (together x y)) ∧ charge delay = ∅ ∧
    agreesHere (later (together x y)) y :=
  ⟨FieldLap130.run true _,FieldLap130.cost true,b,funext (send _ _),m⟩

end Seeker.Arrival255
