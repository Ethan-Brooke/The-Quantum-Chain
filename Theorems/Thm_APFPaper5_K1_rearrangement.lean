/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_rearrangement
title: A rearrangement of the distinctions of a region erases nothing, keeps every overlap and the number on each side, and returns; turning one distinction over is not a rearrangement
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 18:19 HST ("This is just a permutation of the distinctions in a
 region"); the hold sentence adopted 15:43 HST ("Under a hold, distinctions aren't drawn or erased, just
 rearranged"). Def_APFPaper5_K1_RegionSymmetries. Thm_APFPaper5_K3_held_states_and_undo.
consumes_inputs: none.
statement: (rearrange_injective, rearrange_surjective) a rearrangement sends different alignments to different
 alignments and reaches every alignment. (overlap_rearrange) it keeps the overlap of any two alignments.
 (rearrange_keeps_split) it keeps the number of distinctions on each side. (rearrangement_returns) with
 finitely many distinctions every alignment returns after some positive number of steps, and one step is
 undone by repeating. (side_not, turning_one_over_changes_split, turning_one_over_is_not_a_rearrangement)
 turning a single distinction over changes the number on each side, so no rearrangement does it.
reading: when a hold is read as a rearrangement of the distinctions of a region, "erases nothing" and "every
 record returns, undo is a repeat" hold on alignments with no further assumption. The reading itself is
 supplied.
not_claimed: that an admitted hold is a rearrangement; that a rearrangement is admitted or in budget; the
 hold sentence at the level of physical objects (Thm_APFB01_hold_rearranges still carries "erases nothing" as
 a hypothesis there); anything continuous; the rate.
-/
import Definitions.Def_APFPaper5_K1_RegionSymmetries
import Theorems.Thm_APFPaper5_K1_alignment_count
import Theorems.Thm_APFPaper5_K3_held_states_and_undo
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod

set_option autoImplicit false

namespace APFPaper5.K1

theorem rearrange_injective {D : Type*} (sigma : D ≃ D) :
    Function.Injective (rearrange sigma) := by
  intro v w h
  funext d
  have e := congrFun h (sigma.symm d)
  unfold rearrange at e
  rw [Equiv.apply_symm_apply] at e
  exact e

theorem rearrange_surjective {D : Type*} (sigma : D ≃ D) (w : D → Bool) :
    ∃ v : D → Bool, rearrange sigma v = w :=
  ⟨fun d => w (sigma.symm d), by
    funext d
    show w (sigma.symm (sigma d)) = w d
    rw [Equiv.symm_apply_apply]⟩

theorem overlap_rearrange {D : Type*} [Fintype D] (sigma : D ≃ D) (v w : D → Bool) :
    overlapOn Finset.univ (rearrange sigma v) (rearrange sigma w) = overlapOn Finset.univ v w :=
  Equiv.sum_comp sigma (fun d => side (v d) * side (w d))

theorem rearrange_keeps_split {D : Type*} [Fintype D] (sigma : D ≃ D) (v : D → Bool) :
    ∑ d, side (rearrange sigma v d) = ∑ d, side (v d) :=
  Equiv.sum_comp sigma (fun d => side (v d))

theorem rearrangement_returns {D : Type*} [Finite D] (sigma : D ≃ D) (v : D → Bool) :
    ∃ n : ℕ, 0 < n ∧ (rearrange sigma)^[n] v = v ∧
      (rearrange sigma)^[n - 1] (rearrange sigma v) = v := by
  obtain ⟨k, n, hn, h⟩ := APFPaper5.K3.every_state_comes_to_return (rearrange sigma) v
  have e : (rearrange sigma)^[k] ((rearrange sigma)^[n] v) = (rearrange sigma)^[k] v := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact h
  have hv : (rearrange sigma)^[n] v = v := (rearrange_injective sigma).iterate k e
  exact ⟨n, hn, hv, APFPaper5.K3.undo_is_a_repeat (rearrange sigma) v n hn hv⟩

theorem side_not (b : Bool) : side (!b) = - side b := by
  cases b <;> simp [side]

theorem turning_one_over_changes_split {D : Type*} [Fintype D] [DecidableEq D] (v : D → Bool)
    (d0 : D) :
    ∑ d, side (Function.update v d0 (!(v d0)) d) = ∑ d, side (v d) - 2 * side (v d0) := by
  rw [← Finset.add_sum_erase Finset.univ (fun d => side (Function.update v d0 (!(v d0)) d))
      (Finset.mem_univ d0),
    ← Finset.add_sum_erase Finset.univ (fun d => side (v d)) (Finset.mem_univ d0)]
  have h : ∑ d ∈ Finset.univ.erase d0, side (Function.update v d0 (!(v d0)) d)
      = ∑ d ∈ Finset.univ.erase d0, side (v d) :=
    Finset.sum_congr rfl (fun d hd => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])
  rw [h, Function.update_self, side_not]
  ring

theorem turning_one_over_is_not_a_rearrangement {D : Type*} [Fintype D] [DecidableEq D]
    (v : D → Bool) (d0 : D) (sigma : D ≃ D) :
    rearrange sigma v ≠ Function.update v d0 (!(v d0)) := by
  intro h
  have h1 := rearrange_keeps_split sigma v
  rw [h, turning_one_over_changes_split] at h1
  have h2 : side (v d0) ≠ 0 := by
    cases v d0 <;> simp [side]
  apply h2
  linarith

end APFPaper5.K1
