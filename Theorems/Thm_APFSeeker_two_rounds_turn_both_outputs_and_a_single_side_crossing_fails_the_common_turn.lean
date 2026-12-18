/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_two_rounds_turn_both_outputs_and_a_single_side_crossing_fails_the_common_turn
title: A fixed common-turn-compatible operation on one ring cannot selectively negate one side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: A fixed common-turn-compatible operation on one ring cannot selectively negate one side. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_knock_of_the_original_wire_is_one_round_of_the_two_sides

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
theorem twiceBoth (d : D) :
    StripForm.round (StripForm.round (output d)) = -output d ∧
    (J (J d)).1 ≠ d.1 ∧ (J (J d)).2 ≠ d.2 :=
  (show ∀ u : D, StripForm.round (StripForm.round (output u)) = -output u ∧
    (J (J u)).1 ≠ u.1 ∧ (J (J u)).2 ≠ u.2 by decide +kernel) d

theorem rigid {F : D → D} (a : respectsTurn F) (b : keepOne F) :
    F = id := by
  funext d
  have h := (congrArg Prod.fst (a d)).symm.trans (b (J d))
  change (!(F d).2) = !d.2 at h
  exact Prod.ext (b d) (by simpa using congrArg Bool.not h)

theorem oneRingCommon (w : List (RMove 1)) (x : Fin 1 → ℤ × ℤ) :
    sRun w (fun j => StripForm.round (x j)) = fun j => StripForm.round (sRun w x j) := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rw [sRun,ih,sRun]
    cases m with
    | exch σ => rfl
    | knock k =>
      funext j
      have e : j = k := Subsingleton.elim _ _
      subst j
      simp only [sMove,Function.update_self]

/-- Two adjacent headings suffice. A side crossing exists in the calculus,
but this is a question about one fixed run of ring moves. -/
theorem noSideRun (w : List (RMove 1)) (d : D) :
    sRun w (fun _ => output d) 0 = output (mirror d) →
    sRun w (fun _ => output (J d)) 0 ≠ output (mirror (J d)) := by
  intro h
  have e := congrFun (oneRingCommon w (fun _ => output d)) 0
  rw [turnReading d,e,h]
  exact (show ∀ u : D, StripForm.round (output (mirror u)) ≠ output (mirror (J u)) by
    decide +kernel) d

theorem crossing (d : D) :
    output (mirror d) = StripForm.reenter (StripForm.crossOne (StripForm.reenter (output d))) ∧
    (mirror d = J d ∨ mirror d = J (J (J d))) :=
  (show ∀ u : D,
    output (mirror u) = StripForm.reenter (StripForm.crossOne (StripForm.reenter (output u))) ∧
    (mirror u = J u ∨ mirror u = J (J (J u))) by decide +kernel) d

end Seeker.Side251
