/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_scratch_statements_for_modulator_identification
title: Scratch in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Scratch150.lean and its original source and build records.
statement: The original keeper adds its mark beside the original raw listed contents. This same source expression survives settling, all whole selected knocks and the reached two-tick cut.
-/
import Theorems.Thm_APFSeeker_the_prepare_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_split_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_tap_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFMark.Inside

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

namespace Seeker.Scratch150

theorem keeperOwn (m : Memory) (i : Fin 2) :
    (Derivation.flatFinish m).2.1 i = .beside marked (m.1 i) := by
  change Form.beside (drawCell twoModulators.dims m (embed (marksAt twoModulators Finset.univ i)))
    (drawCell twoModulators.dims m (.var i.val)) = _
  rw [an_arrangement_written_as_an_expression_is_drawn_as_itself]
  fin_cases i <;> rfl

theorem settleOwn (w : List (Fin 8)) (s : Room) : (Return.settle w s).2.1 = s.2.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    change (Return.settle w (Return.update i s)).2.1 = _
    rw [ih]
    funext j
    exact a_listed_cell_drawn_is_that_cell twoModulators.dims s.2 j

theorem midpointOwn (k : Fin 2) (s : Room) : (Split150.mid k s).2.1 = s.2.1 := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

/-- The original keeper adds its mark beside the original raw listed contents. This same
source expression survives settling, all whole selected knocks and the reached two-tick cut. -/
theorem scratchAll (m : Memory) (k : Fin 2) (n : Nat) (i : Fin 2) :
    (Split150.mid k (Prepare150.reached k n (afterService89 m))).2.1 i =
      .beside marked (m.1 i) := by
  rw [midpointOwn, Prepare150.own]
  change (Return.settle Return.order (Derivation.flatFinish m)).2.1 i = _
  rw [settleOwn, keeperOwn]

theorem scratchNamed (k : Fin 2) (n : Nat) :
    (Split150.mid k (Prepare150.reached k n (afterService89 named83))).2.1 0 =
      .beside marked (named83.1 0) := scratchAll named83 k n 0

theorem namedIff (k : Fin 2) (n : Nat) (j : Fin 18) (b : Bool) (t : Room) :
    let s := Split150.mid k (Prepare150.reached k n (afterService89 named83))
    Executes step (Tap150.calibrated j b (.beside marked (named83.1 0))) s t ↔
      value (s.2.2 j) = b ∧ t = s :=
  Tap150.calibratedIff _ _ _ _ _ (scratchNamed k n)

end Seeker.Scratch150
