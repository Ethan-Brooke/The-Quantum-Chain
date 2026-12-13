/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_even_the_full_original_listed_read_and_paid_attempt_tree_cannot_tell_a_common_field_phase
title: A common global field phase survives every original observation and guarded attempt
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5 and the original native B06 grid fragment and word semantics.
statement: A finite tree in the original FieldContinuation language has identical answers from scalar-related whole rooms with equal memory for any nonzero scalar.
-/
import Theorems.Thm_APFSeeker_a_common_native_word_cannot_record_a_signed_grid_phase_from_equal_retained_data

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.FieldContinuation
namespace Seeker.RecordPhase135

theorem listed (n : ℤ × ℤ) {g : Ctx} (x : St g) :
    SignInputs.listed (CornerScalar.state n x) = SignInputs.listed x := by
  funext d
  obtain ⟨f,h⟩ := d
  rcases h with ⟨side,rfl⟩ | ⟨place,rfl⟩
  · cases side <;> rfl
  · rfl

/-- The existing policy grants the entire list of observations, as well as a
free yes/no oracle for success of any budgeted word. -/
theorem samePolicyAnswer {A : Type} {g : Ctx} (n : ℤ × ℤ) (hn : n ≠ (0,0))
    (t : Tree A g) (x : St g) : answer t (CornerScalar.state n x) = answer t x := by
  induction t with
  | leaf => rfl
  | look test yes no iy ino =>
    simp only [answer,listed]
    split <;> first | exact iy _ | exact ino _
  | attempt C w yes no iy ino =>
    have ok : InClass C _ (CornerScalar.state n x) ⟨_,w⟩ ↔ InClass C _ x ⟨_,w⟩ :=
      iff_of_eq (congrFun (CornerScalar.profile C n hn x) ⟨_,w⟩)
    simp only [answer]
    by_cases h : InClass C _ x ⟨_,w⟩
    · simp only [if_pos h,if_pos (ok.mpr h),terminalScale,iy]
    · simp only [if_neg h,if_neg (fun a => h (ok.mp a)),ino]

theorem noPolicyReading {A : Type} {g : Ctx} (n : ℤ × ℤ) (hn : n ≠ (0,0))
    (x : St g) {a b : A} (apart : a ≠ b) :
    ¬ ∃ t : Tree A g, answer t x = a ∧ answer t (CornerScalar.state n x) = b := by
  rintro ⟨t,h,k⟩
  exact apart (h.symm.trans ((samePolicyAnswer n hn t x).symm.trans k))

end Seeker.RecordPhase135
