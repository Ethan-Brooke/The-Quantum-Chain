/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_exactly_which_extra_operations_can_reveal_the_missing_common_sign
title: Exactly which extra operations can reveal the missing common sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: Exactly which extra operations can reveal the missing common sign. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_ordinary_knock_predictor_has_exactly_the_common_half_turn_ambiguity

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

/-- An action can coalesce both lifts instead of commuting with the half-turn. -/
theorem criterion {A : Type} (f : A → Pair → Pair) :
    (∀ a, SameFuture f view a (jPhase (jPhase a))) ↔
      ∀ k a, f k (jPhase (jPhase a)) = f k a ∨
        f k (jPhase (jPhase a)) = jPhase (jPhase (f k a)) := by
  constructor
  · intro h k a
    exact (viewIff (f k a) (f k (jPhase (jPhase a)))).mp (h a [k])
  · intro h a xs
    induction xs generalizing a with
    | nil => exact (viewIff a _).mpr (.inr rfl)
    | cons k xs ih =>
      rw [run,run]
      rcases h k a with e|e
      · rw [e]
      · rw [e]
        exact ih _

theorem boundary {A : Type} (f : A → Pair → Pair) :
    (∃ a, ¬SameFuture f view a (jPhase (jPhase a))) ↔
      ∃ k a, view (f k a) ≠ view (f k (jPhase (jPhase a))) := by
  rw [← not_forall,criterion]
  simp only [← viewIff,not_forall]

end Seeker.Track294
