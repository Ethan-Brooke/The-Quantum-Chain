/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_a_fixed_original_process_cannot_distinguish_equal_mark_values_in_its_later_marks
title: Every executed word transfers equality of mark values independently of the field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: Every executed word transfers equality of mark values independently of the field. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierFieldAndTheValuesOfTheTwentyIncomingCells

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

theorem reflectStep {g h : Ctx} (f : Fr g h) (x y : St g) (a : reflects x y) :
    reflects (act f x) (act f y) := by
  obtain ⟨ha,hb⟩ := a
  cases f with
  | grid => exact ⟨ha,hb⟩
  | marks b f =>
    cases f with
    | read => exact ⟨ha,hb⟩
    | wire w =>
      exact APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree _ w _ _ ha hb
  | knockBoth =>
    have snd := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockSecondWire _ _ ha hb
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two y.2).2] at snd
    have fst := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockFirstWire _ _ snd.1 snd.2
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1] at fst
    exact fst

theorem reflectWord {g h : Ctx} (w : Word Fr g h) {x y : St g} {s t : St h}
    (ex : Executes step w x s) (ey : Executes step w y t) (a : reflects x y) :
    reflects s t := by
  induction w with
  | nil => cases ex; cases ey; exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,u⟩ := ex
    obtain ⟨_,⟨_,rfl⟩,v⟩ := ey
    exact ih u v (reflectStep f _ _ a)

theorem bitPair {x y : Room} (h : bits x.2 = bits y.2) : reflects x y :=
  ⟨fun i => congrFun h (.inl i),fun j => congrFun h (.inr j)⟩

theorem twoReads {x y : Room} (q : reflects x y) :
    Reference252.current (firstOf x.2) = Reference252.current (firstOf y.2) ∧
    saved (firstOf x.2) = saved (firstOf y.2) :=
  ⟨Prod.ext (q.2 4) (q.2 8),q.1 0⟩

theorem sameHeadTag {x y : Room} (h : reflects x y) :
    headRead x = headRead y ∧ tag x = tag y := by
  have q := reflectWord lower (east x).1.1 (east y).1.1 h
  obtain ⟨r,b⟩ := twoReads q
  obtain ⟨a,_,_,_,c⟩ := contactReadings x
  obtain ⟨d,_,_,_,e⟩ := contactReadings y
  exact ⟨a.symm.trans (r.trans d),c.symm.trans (b.trans e)⟩

end Seeker.Origins253
