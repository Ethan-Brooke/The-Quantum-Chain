/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 320, 2026-11-30; not gated, not reviewed)
name: APFOne_the_colour_is_not_a_law_of_the_tick_each_tick_changes_every_parts_colour_yet_three_ticks_along_one_axis_or_five_along_turning_axes_keep_a_number
title: The colour is not a law of the tick. Each tick changes every part's colour; yet three ticks along one axis, or
 five along the turning axes, keep a number and change its colour
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 21:00 Pacific: "Yes", to this seat's offer to take Sib's colour
 question. Sib's MSG_326, point 4: is row 182's law, that a branch keeps its place's colour or is rank one, a law of
 the tick for every word of the world, or a fact about the four instruments only? The one way's words through links
 (APFOne.Mirror: OneStep, runThrough); the bridge's row and reach (row 112); the tube form's links; the colour par
 (pass 308).
status: THEOREMS, from the files named.
statement:
 1. par_ahead, par_behind: a step ahead or behind along any axis changes a place's colour.
 2. reach_colour: every place a word with no making can leave anything at has the start's colour plus the word's
    number of ticks.
 3. three_ticks, five_ticks: what two words leave at one place from each unit number, computed.
 4. three_ticks_along_one_axis_keep_a_number_and_change_its_colour: under the tube form, three ticks along the first
    axis take the origin's two unit numbers to the place one step along that axis with a branch map of determinant
    -2; that place has the other colour.
 5. five_ticks_along_the_turning_axes_keep_a_number_and_change_its_colour: under the tube form, ticks along the
    first, second, third, first and second axes, the axis turning one step per tick, take them to the place one
    step behind along the third axis with a branch map of determinant 2 - 2i; that place has the other colour.
note: So row 182 is a fact about the one world's four instruments, not a law of the tick: a word of the world with an
 odd number of ticks can keep a number while changing its colour. Row 182 and every row resting on it stand as filed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Definitions.Def_APFOne_ThePlacesParityTreesWhoseMeetingsAreAtOnePlaceAProductAcrossASplitOfTheNumbersAndTheCNOTWitness
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

open APFPaper6.TurnRule3 APFOne.Parity

namespace APFOne.ColourThm

theorem par_ahead (k : Fin 3) (p : V3) : par (APFPaper6.MarkGrid.ahead k p) = par p + 1 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> simp [par, APFPaper6.MarkGrid.ahead] <;> ring

theorem par_behind (k : Fin 3) (p : V3) : par (APFPaper6.MarkGrid.behind k p) = par p + 1 := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> simp [par, APFPaper6.MarkGrid.behind] <;> ring_nf <;>
    simp [show (-1 : ZMod 2) = 1 from rfl]

/-- Every place a word with no making can leave anything at has the start's colour plus the word's number of
ticks. -/
theorem reach_colour (l : List APFOne.Mirror.OneStep) (hl : APFBridge.NoMake l) :
    ∀ (S : Finset V3) (c : ZMod 2), (∀ q ∈ S, par q = c) →
      ∀ q ∈ APFBridge.reach S l, par q = c + (APFBridge.ticks l : ZMod 2) := by
  induction l with
  | nil => intro S c hS q hq; simpa [APFBridge.reach, APFBridge.ticks] using hS q hq
  | cons st l ih =>
    have hl' : APFBridge.NoMake l := fun st' h => hl st' (List.mem_cons_of_mem _ h)
    cases st with
    | tick k =>
      intro S c hS q hq
      have := ih hl' _ (c + 1) (fun q' hq' => by
        simp only [Finset.mem_union, Finset.mem_image] at hq'
        rcases hq' with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · rw [par_ahead, hS r hr]
        · rw [par_behind, hS r hr]) q hq
      rw [this, APFBridge.ticks]; push_cast; ring
    | make q0 s0 => exact absurd rfl (hl _ (List.mem_cons_self) q0 s0)
    | knock =>
      intro S c hS q hq
      have := ih hl' S c hS q hq
      simpa [APFBridge.ticks] using this

theorem three_ticks :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 0, .tick 0]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ APFBridge.e1) ⟨1, 0, 0⟩ = ⟨0, 2, 1, 0⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 0, .tick 0]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ APFBridge.e2) ⟨1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  constructor <;> decide

theorem five_ticks :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ APFBridge.e1) ⟨0, 0, -1⟩ = ⟨0, -2, -1, -1⟩ ∧
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ APFBridge.e2) ⟨0, 0, -1⟩ = ⟨0, 0, 1, 1⟩ := by
  constructor <;> decide

/-- **Three ticks along one axis keep a number and change its colour.** Under the tube form, from the origin to the
place one step along the first axis: the branch map, read on the two sides from the two unit numbers, has
determinant -2. -/
theorem three_ticks_along_one_axis_keep_a_number_and_change_its_colour :
    par ⟨1, 0, 0⟩ ≠ par ⟨0, 0, 0⟩ ∧
    (Matrix.of ![APFBridge.row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 0, .tick 0] ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ true,
      APFBridge.row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 0, .tick 0] ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ false]).det = -2 := by
  refine ⟨by decide, ?_⟩
  obtain ⟨h1, h2⟩ := three_ticks
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, APFBridge.row, h1, h2, APFBridge.cpart]
  apply Complex.ext <;> simp

/-- **Five ticks along the turning axes keep a number and change its colour.** Under the tube form, ticks along the
first, second, third, first and second axes, from the origin to the place one step behind along the third axis: the
branch map has determinant 2 - 2i. -/
theorem five_ticks_along_the_turning_axes_keep_a_number_and_change_its_colour :
    par ⟨0, 0, -1⟩ ≠ par ⟨0, 0, 0⟩ ∧
    (Matrix.of ![APFBridge.row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1]
        ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ true,
      APFBridge.row APFOne.TubeForm.tubeFormLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1]
        ⟨0, 0, 0⟩ ⟨0, 0, -1⟩ false]).det = 2 - 2 * Complex.I := by
  refine ⟨by decide, ?_⟩
  obtain ⟨h1, h2⟩ := five_ticks
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, APFBridge.row, h1, h2, APFBridge.cpart]
  apply Complex.ext <;> simp

end APFOne.ColourThm
