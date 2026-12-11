/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo_and_the_other_paths_with_one_meeting_are_multiples_of_a_turn
title: For the one world, the try's paths whose reading tells weigh at most a third to the depth of undo, and the
 other paths with one meeting are multiples of a turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:11 Pacific: "Proceed", to this seat's line on the builder's kinds row and the
 undo's weight. This pass's weight on the try's paths whose reading tells. The builder's
 kinds row (pass 322, row 225: one_is_kind, kind_kept, kind_quiet_after_success). This seat's qsucc_sq_sem (each
 quarter-word success has square a twenty-fourth) and raw_transport. The builder's
 the_x_reading_leaves_a_corner_read_on_a_unit_axis (pass 314). Row 223's every_path_of_the_try_is_told_its_map.
status: PROVED, for every sem whose instruments 1 and 2 are the one world's x-reading and quarter word, under every
 rule of meeting.
statement: in words. Number 3 is the helper. The try runs with the quarter word and reads with the x-reading.
 1. (the_quarter_words_misses_keep_a_third) At every situation the quarter word's sixteen branches that are not
    successes keep one third of every vector's weight.
 2. (for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo) For every u
    and v, every run, every depth n and every situation, the weight a vector has on the try's telling paths is at
    most one third to the n times the vector's weight.
 3. (for_the_one_world_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn) For u other
    than the helper: every path of the try with one meeting whose tag is not telling, after a helper holding a
    column with entries of one size, the first not nought, is a multiple of a turn of u beside a column on the
    helper and the helper's old row. This item asks only that instrument 1 is the x-reading.
note: In item 3 the multiple may be nought; then the path weighs nothing. Nothing here says what weight the paths
 of item 3 carry, nor which turn of u each leaves; the turn is read from the path's tag. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_weight_on_the_trys_paths_whose_reading_tells_falls_by_the_misses_share_at_each_depth_of_undo_and_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn
import Theorems.Thm_APFOne_the_kinds_row_the_maps_the_undo_can_hold_are_kept_by_the_quarter_word_and_where_the_x_reading_is_not_quiet_every_success_makes_it_quiet
import Theorems.Thm_APFSib_for_the_one_world_the_making_succeeds_with_weight_at_least_a_hundred_and_eighth_where_the_helpers_stand_at_one_place_and_context_and_tells_flat_resources

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry APFSib.OneTryThm
  APFSib.TryPaths APFSib.TryPathsThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.Telling
  APFSib.UndoWeightThm APFOne.Kinds

namespace APFSib.OneWorldUndoThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- At every situation the quarter word's branches that are not successes keep one third of every vector. -/
theorem the_quarter_words_misses_keep_a_third (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (ψ : W4 → ℂ) :
    (∑ j : Fin (sem x 2).n, if decide (j.val < 16) = true then 0
      else wt (onWay4 3 ((sem x 2).K j) *ᵥ ψ)) = 1 / 3 * wt ψ := by
  have hn : (sem x 2).n = 16 + 16 := by
    obtain ⟨e, -⟩ := APFSib.MakeWeightThm.raw_transport (sem x 2) (quarterRaw x) (h2 x)
    exact e
  have hall : ∑ j : Fin (sem x 2).n, wt (onWay4 3 ((sem x 2).K j) *ᵥ ψ) = wt ψ :=
    wt_sum_one _ (inst_sum (sem := sem) x 2) ψ
  have hs : ∀ j : Fin (sem x 2).n, j.val < 16 → wt (onWay4 3 ((sem x 2).K j) *ᵥ ψ) = 1 / 24 * wt ψ :=
    fun j hj => wt_scal _ _ (by
      rw [APFSib.LabelTreeThm.onWay4_ct, APFSib.LabelTreeThm.onWay4_mul,
        APFSib.MakeWeightThm.qsucc_sq_sem sem h2 x j hj, APFSib.OneHelperThm.onWay4_smul,
        APFSib.OneTryThm.onWay4_one]) ψ
  have e1 : ∀ j : Fin (sem x 2).n, (if decide (j.val < 16) = true then 0
      else wt (onWay4 3 ((sem x 2).K j) *ᵥ ψ)) =
      wt (onWay4 3 ((sem x 2).K j) *ᵥ ψ) - (if j.val < 16 then 1 / 24 * wt ψ else 0) := by
    intro j
    by_cases hj : j.val < 16
    · rw [if_pos (decide_eq_true hj), if_pos hj, hs j hj, sub_self]
    · rw [if_neg (fun h => hj (of_decide_eq_true h)), if_neg hj, sub_zero]
  simp only [e1]
  rw [Finset.sum_sub_distrib, hall, ← Fintype.sum_equiv (finCongr hn).symm
    (fun j : Fin (16 + 16) => if j.val < 16 then 1 / 24 * wt ψ else (0 : ℝ)) _ (fun j => rfl),
    Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.is_lt, if_true, Fin.val_natAdd]
  simp
  ring

/-- **For the one world, the try's paths whose reading tells weigh at most a third to the depth of undo.** -/
theorem for_the_one_world_the_trys_paths_whose_reading_tells_weigh_at_most_a_third_to_the_depth_of_undo
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (u v : Fin 4) (js : (Fin 4 → Sit) → List ℕ) (n : ℕ) (s : Fin 4 → Sit)
    (ψ : W4 → ℂ) :
    mass isTelling ψ (APFSib.TryPaths.tryM sem meets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) js n s) ≤
      (1 / 3) ^ n * wt ψ :=
  the_weight_on_the_trys_paths_whose_reading_tells sem meets u v (fun _ => (2 : Fin 4)) (fun _ => (1 : Fin 4)) js
    IsKind (fun _ j => decide (j.val < 16)) (1 / 3) (by norm_num) APFOne.KindsThm.one_is_kind
    (fun x j G hG => APFOne.KindsThm.kind_kept sem h2 x G hG j)
    (fun x G hG hq j hj => APFOne.KindsThm.kind_quiet_after_success sem h1 h2 x G hG hq j (of_decide_eq_true hj))
    (fun x ψ' => le_of_eq (the_quarter_words_misses_keep_a_third sem h2 x ψ')) n s ψ

/-- **For the one world, a path with one meeting whose reading does not tell is a multiple of a turn.** -/
theorem for_the_one_world_a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (meets : Sit → Sit → Bool) (u v : Fin 4) (hu : u ≠ 3) (q : Sit → Fin 4) (js : (Fin 4 → Sit) → List ℕ)
    (n : ℕ) (s : Fin 4 → Sit) :
    ∀ x ∈ APFSib.TryPaths.tryM sem meets u v q (fun _ => (1 : Fin 4)) js n s, isUndo x.1 = true →
      isTelling x.1 = false → ∀ f e : Fin 2 → ℂ, ‖f 1‖ = ‖f 0‖ → f 0 ≠ 0 →
        ∃ (c : ℂ) (g y : Fin 2 → ℂ), (∀ a, ‖g a‖ = 1) ∧
          x.2.2 * onWay4 3 (Matrix.vecMulVec f e) =
            c • (onWay4 u (Matrix.diagonal g) * onWay4 3 (Matrix.vecMulVec y e)) := by
  obtain ⟨rdSide, axis, hrd, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  intro x hx hU hT f e hf hf0
  obtain ⟨hK, -, hTag, -⟩ := every_path_of_the_try_is_told_its_map sem meets u v q _ js n s x hx
  obtain ⟨t, e', K⟩ := x
  have hK' : K = pathMap u v t := hK
  cases t with
  | none => simp [isUndo] at hU
  | gate r1 r2 G R => simp [isUndo] at hU
  | undo r1 G R =>
    obtain ⟨x', k, hR⟩ := hTag
    obtain ⟨κ, hκ⟩ := hrd x' k
    have hR' := hR.trans hκ
    by_cases hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5
    · rw [if_pos hc] at hR'
      obtain ⟨c, g, hg, hE⟩ := a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn u v hu
        r1 G R κ ![1, 0] _ f e 0 (by simp) hR' hT hf hf0
      exact ⟨c, g, _, hg, by
        show K * onWay4 3 (Matrix.vecMulVec f e) = _
        rw [hK']
        exact hE⟩
    · rw [if_neg hc] at hR'
      obtain ⟨c, g, hg, hE⟩ := a_path_with_one_meeting_whose_reading_does_not_tell_is_a_multiple_of_a_turn u v hu
        r1 G R κ ![0, 1] _ f e 1 (by simp) hR' hT hf hf0
      exact ⟨c, g, _, hg, by
        show K * onWay4 3 (Matrix.vecMulVec f e) = _
        rw [hK']
        exact hE⟩

end APFSib.OneWorldUndoThm
