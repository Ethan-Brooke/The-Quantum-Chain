/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_one_or_two_x_readings_bring_a_number_to_a_corner_at_a_place_of_a_named_parity_so_follow_ons_good_from_each_corner_give_a_full_effect_good_from_every_vector
title: For the one world, one or two x-readings bring a number to a corner at a place of a named parity; so
 follow-ons good from each corner give a full effect good from every vector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 12:28 Pacific: "proceed", to this seat's line on item 7's first row, the register
 brought to a known vector from any vector, and where that leaves its place. This pass's row for all
 instruments. This seat's xread_flips (APFSib.DeliverThm). The builder's row of pass 314
 (the_x_reading_leaves_a_corner_read_on_a_unit_axis) and his row 249 (onWay2_comm_kronF).
status: PROVED, for every sem whose instrument 1 is the one world's x-reading, and every rule of meeting.
statement: in words. "The corner" of a branch of the x-reading is the first on branches 0, 1, 4 and 5 and the
 second on the rest.
 1. (xread_corner) Each branch map of the x-reading leaves its corner: the projector onto the corner, after the
    branch map, is the branch map. So whatever the number held, the branch leaves it at that corner.
 2. (xread_step) A branch of the x-reading of number r leaves the other three numbers where they were, and
    number r at a place of the other parity.
 3. (for_the_one_world_x_readings_bring_a_number_to_a_corner_at_a_place_of_a_named_parity) Let f b be, at every
    situation, a labelled tree: the follow-on for corner b. Let r be a number and π a parity. From every
    situation s there is a labelled tree T, made of one x-reading of number r, or two, each branch followed by
    f of its corner, such that for every label o, every map Y that passes every map on number r, and every η:
    if at every situation that leaves the other three numbers as in s and has number r at a place of parity π,
    the full effect of f b at o, with the corner b of number r on both sides, is at most η from Y there, then
    the full effect of T at o is at most 256 η from Y, entry by entry. Two readings where number r is already
    at parity π, one where it is not.
 4. (for_the_one_world_x_readings_bring_the_register_to_a_corner_at_carrier_0s_parity) The case of the register,
    with π the parity of carrier 0's place and Y a map F on the carriers beside one on the helpers.
note: The follow-ons are asked to be good only from the corner the reading leaves, and only where the number is
 at a place of the named parity. Nothing is asked of what the number held before, or of where its place was.
 The statement gives T only by its full effect; that it is one reading or two is the proof's. Nothing here says
 there are such follow-ons. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_an_act_on_one_number_whose_branches_each_leave_a_corner_then_follow_ons_whose_full_effects_from_that_corner_are_near_a_map_that_passes_the_number_has_full_effect_near_that_map
import Theorems.Thm_APFSib_the_making_changes_each_helpers_parity_monomial_maps_of_one_size_keep_a_flat_resource_flat_and_a_run_of_the_quarter_word_followed_on_a_helper_is_a_program_with_a_form
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint
import Theorems.Thm_APFOne_a_labelled_tree_set_at_a_trees_ends_sums_its_leaves_through_the_first_trees_and_for_the_one_world_the_carriers_maps_on_each_answer_are_the_diagonal_pairs_instrument

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree

namespace APFSib.OneWorldReadResetThm
open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFSib.ReadResetThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ
local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Each branch map of the x-reading leaves its corner. -/
theorem xread_corner (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (j : Fin (sem x 1).n) :
    Matrix.single (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (0 : Fin 2) else 1)
      (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (0 : Fin 2) else 1) (1 : ℂ) * (sem x 1).K j =
      (sem x 1).K j := by
  obtain ⟨rdSide, axis, hK, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  obtain ⟨κ, hκ⟩ := hK x j
  rw [hκ]
  by_cases hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5
  · rw [if_pos hj, if_pos hj]
    ext a c
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.single_apply, smul_eq_mul]
    fin_cases a <;> simp
  · rw [if_neg hj, if_neg hj]
    ext a c
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.single_apply, smul_eq_mul]
    fin_cases a <;> simp

/-- A branch of the x-reading of number r leaves the other three where they were, and r at a place of the other
parity. -/
theorem xread_step (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (s : Fin 4 → Sit) (r : Fin 4) (j : Fin (sem (s r) 1).n) :
    (∀ i, i ≠ r → Function.update s r ((sem (s r) 1).next j) i = s i) ∧
      par (Function.update s r ((sem (s r) 1).next j) r).2.2 = par (s r).2.2 + 1 := by
  refine ⟨fun i hi => Function.update_of_ne hi _ _, ?_⟩
  rw [Function.update_self]
  exact APFSib.DeliverThm.xread_flips sem h1 (s r) j

/-- **For the one world, x-readings bring a number to a corner at a place of a named parity.** -/
theorem for_the_one_world_x_readings_bring_a_number_to_a_corner_at_a_place_of_a_named_parity
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (meets : Sit → Sit → Bool) {k : ℕ} (r : Fin 4) (π : ZMod 2)
    (f : Fin 2 → ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k s')
    (s : Fin 4 → Sit) :
    ∃ T : LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k s,
      ∀ (o : Fin k) (Y : Matrix W4 W4 ℂ), (∀ M : M2', Y * onWay4 r M = onWay4 r M * Y) → ∀ η : ℝ, 0 ≤ η →
        (∀ (b : Fin 2) (s' : Fin 4 → Sit), (∀ i, i ≠ r → s' i = s i) → par (s' r).2.2 = π →
          ∀ p q, ‖(onWay4 r (Matrix.single b b (1 : ℂ)) * (fullEff (f b s') o - Y) *
            onWay4 r (Matrix.single b b (1 : ℂ))) p q‖ ≤ η) →
        ∀ p q, ‖(fullEff T o - Y) p q‖ ≤ 256 * η := by
  have two : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  have other : ∀ a c : ZMod 2, a ≠ c → a + 1 = c := by decide
  by_cases hp : par (s r).2.2 = π
  · -- two readings
    let inner : ∀ j : Fin (sem (s r) 1).n,
        LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k (Function.update s r ((sem (s r) 1).next j)) :=
      fun j => LTreeM.step (B := JAct4 (fun _ => Fin 4) meets) (isem := jsem4 sem meets)
        (Function.update s r ((sem (s r) 1).next j)) (Sum.inl ⟨r, (1 : Fin 4)⟩)
        (fun j' => f (if j'.val = 0 ∨ j'.val = 1 ∨ j'.val = 4 ∨ j'.val = 5 then (0 : Fin 2) else 1)
          (Function.update (Function.update s r ((sem (s r) 1).next j)) r
            ((sem ((Function.update s r ((sem (s r) 1).next j)) r) 1).next j')))
    refine ⟨LTreeM.step (B := JAct4 (fun _ => Fin 4) meets) (isem := jsem4 sem meets) s
      (Sum.inl ⟨r, (1 : Fin 4)⟩) inner, ?_⟩
    intro o Y hY η hη hf p q
    have hin : ∀ j p q, ‖(fullEff (inner j) o - Y) p q‖ ≤ 16 * η := fun j p q =>
      an_act_that_leaves_a_corner_then_follow_ons_good_from_that_corner (A := fun _ => Fin 4) sem meets
        (Function.update s r ((sem (s r) 1).next j)) r (1 : Fin 4)
        (fun j' => if j'.val = 0 ∨ j'.val = 1 ∨ j'.val = 4 ∨ j'.val = 5 then (0 : Fin 2) else 1)
        (fun j' => xread_corner sem h1 _ j') _ o Y hY η hη
        (fun j' p q => hf _ _
          (fun i hi => ((xread_step sem h1 (Function.update s r ((sem (s r) 1).next j)) r j').1 i hi).trans
            ((xread_step sem h1 s r j).1 i hi))
          (by
            rw [(xread_step sem h1 (Function.update s r ((sem (s r) 1).next j)) r j').2,
              (xread_step sem h1 s r j).2, hp]
            exact two π) p q) p q
    have hout := an_act_that_leaves_a_corner_then_follow_ons_good_from_that_corner (A := fun _ => Fin 4) sem
      meets s r (1 : Fin 4)
      (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (0 : Fin 2) else 1)
      (fun j => xread_corner sem h1 _ j) inner o Y hY (16 * η) (mul_nonneg (by norm_num) hη)
      (fun j p q => corner_proj_entry_le r _ _ (16 * η) (hin j) (mul_nonneg (by norm_num) hη) p q) p q
    linarith
  · -- one reading
    let after : ∀ j : Fin (sem (s r) 1).n,
        LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k (Function.update s r ((sem (s r) 1).next j)) :=
      fun j => f (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (0 : Fin 2) else 1)
        (Function.update s r ((sem (s r) 1).next j))
    refine ⟨LTreeM.step (B := JAct4 (fun _ => Fin 4) meets) (isem := jsem4 sem meets) s
      (Sum.inl ⟨r, (1 : Fin 4)⟩) after, ?_⟩
    intro o Y hY η hη hf p q
    have hout := an_act_that_leaves_a_corner_then_follow_ons_good_from_that_corner (A := fun _ => Fin 4) sem
      meets s r (1 : Fin 4)
      (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (0 : Fin 2) else 1)
      (fun j => xread_corner sem h1 _ j) after o Y hY η hη
      (fun j p q => hf _ _ (xread_step sem h1 s r j).1
        (by
          rw [(xread_step sem h1 s r j).2]
          exact other _ _ hp) p q) p q
    linarith

/-- **The register's case.** -/
theorem for_the_one_world_x_readings_bring_the_register_to_a_corner_at_carrier_0s_parity
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (meets : Sit → Sit → Bool) {k : ℕ}
    (f : Fin 2 → ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k s')
    (s : Fin 4 → Sit) :
    ∃ T : LTreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) k s,
      ∀ (o : Fin k) (F : M4) (η : ℝ), 0 ≤ η →
        (∀ (b : Fin 2) (s' : Fin 4 → Sit), (∀ i, i ≠ 2 → s' i = s i) → par (s' 2).2.2 = par (s 0).2.2 →
          ∀ p q, ‖(onWay4 2 (Matrix.single b b (1 : ℂ)) * (fullEff (f b s') o - APFTarget.kron F (1 : M4)) *
            onWay4 2 (Matrix.single b b (1 : ℂ))) p q‖ ≤ η) →
        ∀ p q, ‖(fullEff T o - APFTarget.kron F (1 : M4)) p q‖ ≤ 256 * η := by
  obtain ⟨T, hT⟩ := for_the_one_world_x_readings_bring_a_number_to_a_corner_at_a_place_of_a_named_parity sem h1
    meets 2 (par (s 0).2.2) f s
  exact ⟨T, fun o F η hη hf => hT o (APFTarget.kron F (1 : M4))
    (fun M => APFOne.InstrLeavesThm.onWay2_comm_kronF F M) η hη hf⟩

end APFSib.OneWorldReadResetThm
