/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_allowing_the_same_reference_sequence_separates_all_sixteen_held_pairs
title: Allowing the same reference sequence separates all sixteen held pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: Allowing the same reference sequence separates all sixteen held pairs. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_ordinary_knock_predictor_has_exactly_the_common_half_turn_ambiguity
import Theorems.Thm_APFSeeker_the_original_word_pays_for_each_choice_and_the_common_flight

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open APFSib.Predictor (SameFuture run)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem revealed (a d : Pair) :
    view a = view d ∧ view (extend none a) = view (extend none d) ↔ a = d := by
  rw [viewIff,viewIff]
  rcases a with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  revert i j k l
  decide +kernel

theorem resolved (a d : Pair) : SameFuture extend view a d ↔ a = d := by
  constructor
  · exact fun f => (revealed a d).mp ⟨f [],f [none]⟩
  · rintro rfl _
    rfl

theorem realizeSchedule (h : served C hr b w s a) (m : ℕ) (xs : List (Option Bool)) :
    served C hr b (commanded m w xs) (stageAt m s xs) (run extend xs a) := by
  induction xs generalizing a w s with
  | nil => exact h
  | cons x xs ih =>
    cases x with
    | none => exact ih (Home293.fromAny h 0).1
    | some k => exact ih (movePaid h m k)

theorem namedSchedule (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home a ∧
      ∀ m xs, served C hr b (commanded m (startLeg 0 0) xs) (stageAt m home xs)
        (run extend xs a) := by
  obtain ⟨a,k⟩ := originalPair C hc hr
  exact ⟨a,fun b => ⟨(k b).1,(k b).2,realizeSchedule (k b).2⟩⟩

end Seeker.Track294
