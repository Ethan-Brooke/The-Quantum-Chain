/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_ordinary_knock_predictor_has_exactly_the_common_half_turn_ambiguity
title: The ordinary knock predictor has exactly the common half turn ambiguity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The ordinary knock predictor has exactly the common half turn ambiguity. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerSchedulesOfKnocksWithAnOptionalCompanionAlignment
import Theorems.Thm_APFSeeker_the_old_product_takes_the_same_step_for_either_ring_but_the_matrix_separates_them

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

theorem viewIff (a d : Pair) :
    view a = view d ↔ d = a ∨ d = jPhase (jPhase a) := by
  rw [← twoChoices,← topIff]
  simp only [view,Prod.mk.injEq]

theorem actualView {d : Pair} {x : Room} (h : paired s a) (k : paired x d) (p q : V3) :
    view a = view d ↔ joint a = joint d ∧ matrixOf (asOne s) = matrixOf (asOne x) :=
  (viewIff _ _).trans (classification h k p q).symm

theorem stable (a : Pair) (k : Bool) :
    shift k (jPhase (jPhase a)) = jPhase (jPhase (shift k a)) := by
  rcases a with ⟨i,j⟩
  revert i j k
  decide +kernel

theorem blind (a : Pair) (ks : List Bool) :
    run shift ks (jPhase (jPhase a)) = jPhase (jPhase (run shift ks a)) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih => rw [run,run,stable,ih]

theorem ordinary (a d : Pair) :
    SameFuture shift view a d ↔ d = a ∨ d = jPhase (jPhase a) := by
  constructor
  · exact fun f => (viewIff a d).mp (f [])
  · rintro (rfl|rfl) ks
    · rfl
    · exact (viewIff _ _).mpr (.inr (blind _ _))

end Seeker.Track294
