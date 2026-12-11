/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_an_act_on_one_number_whose_branches_each_leave_a_corner_then_follow_ons_whose_full_effects_from_that_corner_are_near_a_map_that_passes_the_number_has_full_effect_near_that_map
title: An act on one number whose branches each leave a corner, then follow-ons whose full effects from that
 corner are near a map that passes the number, has full effect near that map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:28 Pacific: "proceed", to this seat's line on item 7's first row, the register
 brought to a known vector from any vector. This seat's labelled trees (APFSib.LabelTree: LTreeM, fullEff) and
 onWay4_mul, onWay4_ct, onWay4_complete; row 220 (onWay4_diagonal). The builder's row 247 (cs_bound).
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. Number i is one of the four. "The corner b of number i on both sides" of a map G is G
 between the projector of number i onto its corner b, before and after.
 1. (fullEff_act) The full effect of an act on number i, then a labelled tree for each branch, is the sum over
    the branches of the branch map's adjoint, the tree's full effect, and the branch map, each as it sits on
    number i.
 2. (corner_proj_diag, corner_proj_ct, corner_proj_entry_le) The projector of number i onto a corner is a
    diagonal of ones and noughts; it is its own adjoint; and a map between two of them has no entry larger than
    the map's.
 3. (a_reading_that_leaves_a_corner_then_maps_good_from_that_corner) Let maps K j on one number have squares
    summing to one, each K j leaving the corner b j: the projector onto b j after K j is K j. Let Y pass every
    map on number i. If each G j, with the corner b j of number i on both sides, is at most η from Y there,
    entry by entry, then the sum of K jᴴ G j K j on number i is at most 16 η from Y, entry by entry.
 4. (an_act_that_leaves_a_corner_then_follow_ons_good_from_that_corner) So for an act on number i whose every
    branch leaves a corner: if each branch's follow-on has full effect at most η from Y with that corner of
    number i on both sides, the whole has full effect at most 16 η from Y.
note: What the number held before the act does not enter: only the follow-on's full effect from the corner the
 branch leaves is asked. Y may be any map that passes every map on number i; a map on the other three numbers
 beside one on number i is such a map. Nothing here names a world or says an act leaves a corner. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_tree_near_a_map_on_the_three_held_then_readings_of_the_register_near_its_corners_give_the_carriers_that_maps_instrument_and_a_labelled_tree_runs_on_one_number
import Theorems.Thm_APFSib_through_one_flat_helper_two_read_meetings_with_a_quarter_word_success_between_are_CZ_on_the_two_numbers_met_up_to_a_turn_of_each_and_one_meeting_read_out_is_a_turn_of_one

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree

namespace APFSib.ReadResetThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type}

/-- The full effect of an act on one number, then a labelled tree for each branch. -/
theorem fullEff_act (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {k : ℕ} (s : Fin 4 → S) (i : Fin 4)
    (a : A (s i))
    (child : (j : Fin (sem (s i) a).n) →
      LTreeM (JAct4 A meets) (jsem4 sem meets) k (Function.update s i ((sem (s i) a).next j))) (o : Fin k) :
    fullEff (LTreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (Sum.inl ⟨i, a⟩) child) o =
      ∑ j, (onWay4 i ((sem (s i) a).K j))ᴴ * fullEff (child j) o * onWay4 i ((sem (s i) a).K j) := rfl

theorem corner_proj_diag (i : Fin 4) (b : Fin 2) :
    onWay4 i (Matrix.single b b (1 : ℂ)) =
      Matrix.diagonal fun w : W4 => if side4 i w = b then (1 : ℂ) else 0 := by
  have e : Matrix.single b b (1 : ℂ) = Matrix.diagonal fun a : Fin 2 => if a = b then (1 : ℂ) else 0 := by
    ext x y
    rw [Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hbx : b = x
      · subst hbx
        simp
      · rw [if_neg (fun h => hbx h.1), if_pos rfl, if_neg (fun h => hbx h.symm)]
    · rw [if_neg (fun h => hxy (h.1.symm.trans h.2)), if_neg hxy]
  rw [e, APFSib.OneHelperThm.onWay4_diagonal]

theorem corner_proj_ct (i : Fin 4) (b : Fin 2) :
    (onWay4 i (Matrix.single b b (1 : ℂ)))ᴴ = onWay4 i (Matrix.single b b (1 : ℂ)) := by
  rw [corner_proj_diag, Matrix.diagonal_conjTranspose]
  congr 1
  funext w
  by_cases h : side4 i w = b
  · simp [h]
  · simp [h]

theorem corner_proj_entry_le (i : Fin 4) (b : Fin 2) (X : Matrix W4 W4 ℂ) (η : ℝ) (hX : ∀ p q, ‖X p q‖ ≤ η)
    (hη : 0 ≤ η) (p q : W4) :
    ‖(onWay4 i (Matrix.single b b (1 : ℂ)) * X * onWay4 i (Matrix.single b b (1 : ℂ))) p q‖ ≤ η := by
  rw [corner_proj_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : side4 i p = b
  · by_cases hq : side4 i q = b
    · rw [if_pos hp, if_pos hq, one_mul, mul_one]
      exact hX p q
    · rw [if_neg hq, mul_zero, norm_zero]
      exact hη
  · rw [if_neg hp, zero_mul, zero_mul, norm_zero]
    exact hη

/-- **A reading that leaves a corner, then maps good from that corner.** -/
theorem a_reading_that_leaves_a_corner_then_maps_good_from_that_corner (i : Fin 4) {n : ℕ} (K : Fin n → M2')
    (hK : ∑ j, (K j)ᴴ * K j = 1) (b : Fin n → Fin 2)
    (hb : ∀ j, Matrix.single (b j) (b j) (1 : ℂ) * K j = K j)
    (G : Fin n → Matrix W4 W4 ℂ) (Y : Matrix W4 W4 ℂ) (hY : ∀ M : M2', Y * onWay4 i M = onWay4 i M * Y)
    (η : ℝ) (hη : 0 ≤ η)
    (hG : ∀ j p q, ‖(onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (G j - Y) *
      onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) p q‖ ≤ η) (p q : W4) :
    ‖(∑ j, (onWay4 i (K j))ᴴ * G j * onWay4 i (K j) - Y) p q‖ ≤ 16 * η := by
  have hA : ∀ j, onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * onWay4 i (K j) = onWay4 i (K j) := fun j => by
    rw [APFSib.LabelTreeThm.onWay4_mul, hb j]
  have hA' : ∀ j, (onWay4 i (K j))ᴴ * onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) = (onWay4 i (K j))ᴴ :=
    fun j => by
      have h := congrArg Matrix.conjTranspose (hA j)
      rw [Matrix.conjTranspose_mul, corner_proj_ct] at h
      exact h
  have hcomp := APFSib.ResWorldThm.onWay4_complete i K hK
  have e1 : ∀ j, (onWay4 i (K j))ᴴ * (onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (G j - Y) *
      onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) * onWay4 i (K j) =
      (onWay4 i (K j))ᴴ * G j * onWay4 i (K j) - (onWay4 i (K j))ᴴ * onWay4 i (K j) * Y := fun j => by
    calc (onWay4 i (K j))ᴴ * (onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (G j - Y) *
          onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) * onWay4 i (K j)
        = ((onWay4 i (K j))ᴴ * onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) * (G j - Y) *
            (onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * onWay4 i (K j)) := by
          simp only [Matrix.mul_assoc]
      _ = (onWay4 i (K j))ᴴ * (G j - Y) * onWay4 i (K j) := by rw [hA' j, hA j]
      _ = (onWay4 i (K j))ᴴ * G j * onWay4 i (K j) - (onWay4 i (K j))ᴴ * (Y * onWay4 i (K j)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (onWay4 i (K j))ᴴ Y]
      _ = (onWay4 i (K j))ᴴ * G j * onWay4 i (K j) - (onWay4 i (K j))ᴴ * onWay4 i (K j) * Y := by
          rw [hY, ← Matrix.mul_assoc]
  have key : ∑ j, (onWay4 i (K j))ᴴ * G j * onWay4 i (K j) - Y =
      ∑ j, (onWay4 i (K j))ᴴ * (onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (G j - Y) *
        onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) * onWay4 i (K j) := by
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_sub_distrib, ← Finset.sum_mul, hcomp, Matrix.one_mul]
  have h := APFOne.InstrThm.cs_bound (fun j => onWay4 i (K j)) hcomp
    (fun j => onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (G j - Y) *
      onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) η hη hG (1 : Matrix W4 W4 ℂ) p q
  have hc : (Fintype.card W4 : ℝ) = 16 := by
    show (Fintype.card ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ) = 16
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply_eq, Complex.one_re]
    at h
  rw [hc] at h
  rw [key]
  linarith

/-- **An act that leaves a corner, then follow-ons good from that corner.** -/
theorem an_act_that_leaves_a_corner_then_follow_ons_good_from_that_corner (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool) {k : ℕ} (s : Fin 4 → S) (i : Fin 4) (a : A (s i))
    (b : Fin (sem (s i) a).n → Fin 2)
    (hb : ∀ j, Matrix.single (b j) (b j) (1 : ℂ) * (sem (s i) a).K j = (sem (s i) a).K j)
    (child : (j : Fin (sem (s i) a).n) →
      LTreeM (JAct4 A meets) (jsem4 sem meets) k (Function.update s i ((sem (s i) a).next j))) (o : Fin k)
    (Y : Matrix W4 W4 ℂ) (hY : ∀ M : M2', Y * onWay4 i M = onWay4 i M * Y) (η : ℝ) (hη : 0 ≤ η)
    (hG : ∀ j p q, ‖(onWay4 i (Matrix.single (b j) (b j) (1 : ℂ)) * (fullEff (child j) o - Y) *
      onWay4 i (Matrix.single (b j) (b j) (1 : ℂ))) p q‖ ≤ η) (p q : W4) :
    ‖(fullEff (LTreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (Sum.inl ⟨i, a⟩) child) o - Y) p q‖ ≤
      16 * η := by
  rw [fullEff_act]
  exact a_reading_that_leaves_a_corner_then_maps_good_from_that_corner i (sem (s i) a).K (sem (s i) a).sum_one b hb
    (fun j => fullEff (child j) o) Y hY η hη hG p q

end APFSib.ReadResetThm
