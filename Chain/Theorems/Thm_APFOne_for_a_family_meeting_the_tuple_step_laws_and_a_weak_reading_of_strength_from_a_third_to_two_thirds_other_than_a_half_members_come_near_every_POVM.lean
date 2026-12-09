/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 303, 2026-11-29; not gated, not reviewed)
name: APFOne_for_a_family_meeting_the_tuple_step_laws_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_members_come_near_every_POVM
title: For a family meeting the tuple step laws and a weak reading of a strength from a third to two thirds, other
 than a half, members come as near as one likes to every POVM
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task"; 21:10: "Proceed". Sib's MSG_261 (21:09): the split, M4 hers, the form without closure, M5 and M6 this
 seat's. This seat's MSG_262 (21:17). Sib's M1 and M2 (rows 165 and 166), and row 167.
status: A theorem over Sib's tuple laws, their approached tuples (row 165) and row 167. Nothing is derived from the inputs.
statement: in words.
 1. (step_laws_and_a_weak_reading_come_near_every_POVM) For a family R meeting TupStepLaws, with no closure asked, and
    HasWeak R p for p in [1/3, 2/3] other than 1/2: for every situation s, every E with each E o PCf and Σₒ E o = 1,
    and every δ > 0, some member G of R s has every outcome's G o − E o Small to δ.
note: This is M3 without closure: row 167 applied to TupApproached R, through Sib's tup_approached_laws and
 tup_approached_weak. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_tuple_laws_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple

namespace APFOne.Core

/-- M3 without closure. For a family meeting the tuple step laws and a weak law of a strength from a third to two
thirds other than a half, members come as near as one likes to every POVM, at every situation. -/
theorem step_laws_and_a_weak_reading_come_near_every_POVM {S : Type} {k : ℕ} {R : S → Set (Fin k → M2)}
    (L : TupStepLaws R) (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p ≤ 2 / 3) (hne : p ≠ 1 / 2) (hW : HasWeak R p)
    (s : S) (E : Fin k → M2) (hE : ∀ o, PCf (E o)) (hS : ∑ o, E o = 1) :
    ∀ δ : ℝ, 0 < δ → ∃ G ∈ R s, ∀ o, Small δ (G o - E o) := by
  obtain ⟨L'⟩ := tup_approached_laws L
  have hW' := tup_approached_weak p (by linarith) (by linarith) hW
  exact tuple_laws_and_a_weak_reading_hold_every_POVM L' p hp hp2 hne hW' s E hE hS

end APFOne.Core
