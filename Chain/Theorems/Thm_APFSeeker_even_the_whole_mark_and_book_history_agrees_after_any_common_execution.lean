/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_even_the_whole_mark_and_book_history_agrees_after_any_common_execution
title: Whole raw memory, book, profiles and policy answers coincide after each common prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: Whole raw memory, book, profiles and policy answers coincide after each common prefix. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_signs_survive_every_shared_clock_cycle_with_identical_source_marks
import Theorems.Thm_APFSeeker_one_common_earlier_room_per_mark_reading_is_the_exact_missing_condition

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

theorem profiles {g : Ctx} {s t : St g} (h : observable s t) (K : NNReal) :
    InClass K g s = InClass K g t := by
  funext w
  exact propext (and_congr_left fun _ => h.2.2 w.2)

theorem everyPrefix {x y : Room} (p : possible x) (q : possible y) (eq : x.2 = y.2)
    {d : Ctx} (w : Word Fr gTwo d) {s : St d} (a : Executes step w x s) :
    ∃ t, Executes step w y t ∧ s.2 = t.2 ∧ s.1.1 = t.1.1 ∧
      (∀ K, InClass K d s = InClass K d t) ∧
      (∀ (A : Type) (k : Tree A d), FieldContinuation.answer k s = FieldContinuation.answer k t) := by
  have h := hiddenField p q (congrArg bits eq)
  obtain ⟨t,b⟩ := (h.2.2 w).mp ⟨s,a⟩
  have r := nextObservation h a b
  exact ⟨t,b,(First224.separate _ a b).1 eq,r.1,profiles r,fun _ k => noTreeDifference k r⟩

theorem otherSource (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {i : Bool} (h : stable x) (a : x = cutAt x.2 i) :
    ∃ y : Room, stable y ∧ y = cutAt y.2 (!i) ∧ x.2 = y.2 ∧
      observable x y ∧ (∀ K, Return.cls K x = Return.cls K y) ∧
      earlierSign x.1.2 ≠ earlierSign y.1.2 ∧ ¬ fromOne C hr x y ∧
      leg C hr x (.nil _) x.2 i ∧ leg C hr y (.nil _) y.2 (!i) := by
  let y := cutAt x.2 (!i)
  have b : y = cutAt y.2 (!i) := selfCut _ _
  have e : x.2 = y.2 := rfl
  have h' : stable y := fun j => h j
  have k := hiddenField (priorPossible a) (priorPossible b) (congrArg bits e)
  have n : earlierSign x.1.2 ≠ earlierSign y.1.2 := by
    rw [priorSign a,priorSign b]
    cases i <;> decide
  exact ⟨y,h',b,e,k,fun K => Quot.sound (profiles k K),n,
    mt (commonSource C hc hr a b).mp n,priced C hc hr a,priced C hc hr b⟩

end Seeker.Source254
