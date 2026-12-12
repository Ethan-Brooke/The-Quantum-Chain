/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_every_native_word_preserves_the_integer_axis_of_each_joint_corner
title: Every executable original word preserves the real or imaginary axis restriction at each corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on word execution, Paper 5 Supplement v7.33 on joint readings and the original world's fragment interpreter.
status: All finite native words on any source field with the specified real and imaginary axes.
statement: Either clock advances the field's integer offset by one, the coupled knock advances it by two, and all local and pair makings and every marks fragment preserve it. A single offset works simultaneously at every pair of places after the whole word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_fields_masks_and_two_ticks_preserve_the_corner_axes
import Theorems.Thm_APFOne_in_the_one_world_each_world_runs_and_bills_as_alone_and_the_coupled_step_turns_the_grid_with_the_modulators_touching_no_record_of_the_grid_and_keeping_them_in_step

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField)

namespace Seeker.Phase126

private theorem turn (t : ℤ) (F : JField) (v : Valid t F) : Valid (t+2) (turnField F) := by
  intro p q
  rw [show t+2-height p-height q = (t-height p-height q)+2 by ring,bandFlip]
  have h := v p q
  generalize band (t-height p-height q) = b at h ⊢
  cases b <;> obtain ⟨h1,h2,h3,h4⟩ := h <;>
    simp [axis,turnField,turnJ,turn_eq, *]

theorem fragment {g h : Ctx} (f : Fr g h) (x : St g) {t : ℤ} (v : Valid t x.1.2) :
    ∃ s : ℤ, Valid s (act f x).1.2 := by
  cases f with
  | marks _ _ => exact ⟨t,v⟩
  | knockBoth _ => exact ⟨t+2,turn _ _ v⟩
  | grid _ f =>
    cases f with
    | rd _ _ _ => exact ⟨t,v⟩
    | rdPair _ _ => exact ⟨t,v⟩
    | mk w p s =>
      cases w
      · exact ⟨t,madeSecond _ _ v p s⟩
      · exact ⟨t,madeFirst _ _ v p s⟩
    | mkPair p s => exact ⟨t,madePair _ _ v p s⟩
    | tick1 => exact ⟨t+1,first _ _ v _⟩
    | tick2 => exact ⟨t+1,second _ _ v _⟩

theorem along {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) {t : ℤ} (v : Valid t x.1.2) : ∃ s : ℤ, Valid s y.1.2 := by
  induction w generalizing t with
  | nil _ => cases run; exact ⟨t,v⟩
  | cons f _ ih =>
    obtain ⟨z,⟨_,rfl⟩,rest⟩ := run
    obtain ⟨u,ok⟩ := fragment f _ v
    exact ih rest ok

end Seeker.Phase126
