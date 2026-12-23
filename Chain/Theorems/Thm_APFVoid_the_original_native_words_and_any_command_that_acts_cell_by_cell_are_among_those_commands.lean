/-
name: APFVoid_the_original_native_words_and_any_command_that_acts_cell_by_cell_are_among_those_commands
title: The original native words, and any command that acts cell by cell, are among those commands
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With plain links the ticks are the original grid's, those of Seeker 199 among them.
 2. Every original native word keeps a field in the reached class.
 3. No command that acts on the value at each cell and keeps blanks blank gives either signed field at the relay cut.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_no_list_of_linked_ticks_walks_back_turns_and_makes_from_the_one_packet_start_reaches_either_signed_field
import Theorems.Thm_APFVoid_with_the_three_service_keys_and_two_lane_contacts_any_spatial_records_keep_the_bill_at_five_just_when_they_are_among_the_five
import Definitions.Def_APFVoid_TheSevenPlaceTestOfTheReferenceTheSignedTargetAndPreparedFields

set_option autoImplicit false

namespace Astra.SpatialReadback093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField)

open APFSib.Links

open SpatialEndpoint093 (Prepared forward)

/-- With trivial links the two clocks in the endpoint test are the original
    two-way grid clocks, including the second-way tick used by Seeker 199. -/
theorem flatClocks (k : Fin 3) (F : JField) :
    forward true k (fun _ => 0) F = TwoWaysGrid.tickFirst k F ∧
    forward false k (fun _ => 0) F = TwoWaysGrid.tickSecond k F := by
  have flat (f : V3 → Num4) : tickThrough k (fun _ => 0) f = MarkGrid.tickField k f := by
    funext p; simp [tickThrough,iPow_zero,MarkGrid.tickField,trueFrom]
  constructor <;> funext p q <;>
    simp [forward,tickFirstThrough,tickSecondThrough,TwoWaysGrid.tickFirst,TwoWaysGrid.tickSecond,flat]

theorem seekerTicks {F : JField} (h : Prepared F) (k : Fin 3) :
    Prepared (TwoWaysGrid.tickFirst k F) ∧ Prepared (TwoWaysGrid.tickSecond k F) := by
  rw [← (flatClocks k F).1,← (flatClocks k F).2]
  exact ⟨.hop h true k _,.hop h false k _⟩

open APFPaper1.Continuation

theorem nativeStep {g h : Ctx} (f : Fr g h) (x : St g) (a : Prepared x.1.2) :
    Prepared (act f x).1.2 := by
  cases f with
  | marks => exact a
  | knockBoth =>
    have eq : APFOne.turnField x.1.2 = turnJointAt (fun _ _ => 1) x.1.2 := by
      rfl
    change Prepared (APFOne.turnField _)
    rw [eq]
    exact .phase a _
  | grid _ op =>
    cases op with
    | rd | rdPair => exact a
    | mk w p s => exact .wayMake a w p s
    | mkPair p s => exact .make a p s
    | tick1 => exact (seekerTicks a _).1
    | tick2 => exact (seekerTicks a _).2

theorem nativeWord {g h : Ctx} (w : Word Fr g h) (x : St g) (a : Prepared x.1.2) :
    Prepared (FieldContinuation.terminal w x).1.2 := by
  induction w with
  | nil => exact a
  | cons f tail ih => exact ih _ (nativeStep f x a)

/-- An addresswise controller acting on the value already at each cell, and
    fixing a blank, is covered by the intermediate-cut test. -/
theorem localCommand (F : JField) (f : V3 → V3 → TwoWays.Joint2 → TwoWays.Joint2)
    (blank : ∀ p q, f p q TwoWaysGrid.zeroJ = TwoWaysGrid.zeroJ) :
    SpatialClock093.Step F (fun p q => f p q (F p q)) :=
  .stay (fun p q e => (congrArg (f p q) e).trans (blank p q))

end Astra.SpatialReadback093
