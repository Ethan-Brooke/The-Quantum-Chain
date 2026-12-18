/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_control_wire_uses_the_two_actual_outputs_and_leaves_the_first_ring_untouched
title: The wire chooses from the ring itself and the two extra knocks on its own marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The wire chooses from the ring itself and the two extra knocks on its own marks. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ASecondRingWireThatUsesTheTwoOutputsToSelectThePairOfTurns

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
theorem togetherValue (s : Room) :
    value (drawCell twoModulators.dims s.2 together) = equalBits s := by
  let a := (reading s 1).1
  let b := (reading s 1).2
  change (!(a || b) || !(!a || !b)) = (a == b)
  cases a <;> cases b <;> decide

theorem pairWire (s : Room) : runWire twoModulators.dims evenPair s.2 = (delayed s).2 := by
  rw [evenPair,APFMark.Wired.one_wire_after_another_is_a_wire,
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2,
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).2]
  rfl

theorem conditional (s : Room) (x y : Expr) :
    value (drawCell twoModulators.dims s.2 (chooseCell together x y)) =
      if equalBits s then value (drawCell twoModulators.dims s.2 x)
      else value (drawCell twoModulators.dims s.2 y) := by
  rw [← togetherValue]
  let a := value (drawCell twoModulators.dims s.2 together)
  let p := value (drawCell twoModulators.dims s.2 x)
  let q := value (drawCell twoModulators.dims s.2 y)
  change (!(!a || !p) || !(!!a || !q)) = (if a then p else q)
  cases a <;> cases p <;> cases q <;> decide

theorem allCells (s : Room) (j : Fin 9) :
    value ((secondOf (localResult s).2).2 j) =
      if equalBits s then value ((secondOf s.2).2 j)
      else value ((secondOf (delayed s).2).2 j) := by
  rw [← pairWire]
  let idx : Fin 18 := ⟨j.val + 9,Nat.add_lt_add_right j.isLt 9⟩
  have eq : (secondOf (localResult s).2).2 j =
      drawCell twoModulators.dims s.2
        (chooseCell together (.var (2+idx.val)) (evenPair.2 idx)) := by
    dsimp only [idx]
    fin_cases j <;> rfl
  rw [eq,conditional]
  have cell : drawCell twoModulators.dims s.2 (.var (2+idx.val)) = (secondOf s.2).2 j := by
    dsimp only [idx]
    fin_cases j <;> rfl
  rw [cell]
  rfl

theorem chooseLocally (s : Room) :
    firstOf (localResult s).2 = firstOf s.2 ∧
    context89 (localResult s).2 1 =
      if equalBits s then context89 s.2 1 else context89 (delayed s).2 1 := by
  constructor
  · refine Prod.ext ?_ ?_
    · funext j
      fin_cases j
      rfl
    · funext j
      fin_cases j <;> rfl
  · change readsCell (secondOf (localResult s).2) =
      if equalBits s then readsCell (secondOf s.2) else readsCell (secondOf (delayed s).2)
    have k := allCells s 0
    cases h : equalBits s <;>
      simp only [h,Bool.false_eq_true,if_false,if_true] at k <;>
      simp only [readsCell,allCells,h,Bool.false_eq_true,if_false,if_true] <;>
      exact Prod.ext k rfl

end Seeker.Side251
