/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_with_one_link_of_count_one_the_common_quarter_turn_comes_from_six_ticks_read_by_makings_so_clause_4_holds_with_no_quarter_turn_among_the_actions
title: With one link of count one, the common quarter turn is an eighth of the sum of two products of the first way's six ticks read by its makings across the sides; so the one world's actions at a place generate every complex map of the joint with no quarter turn among them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 13:31 Pacific: "yes, proceed as advised" (Amendment C to THE ONE
 PLAN, step 1). Pass 246. This seat's script outside Lean (13:30 Pacific), which found the real algebra without the
 quarter turn to be everything for one way and for the joint.
status: Every statement is about the SUPPLIED quarter-turn one world with one link of count one on each way, read
 at the origin, and about the maps of a joint at a place. Nothing is derived from the inputs. The orientation of
 the quarter turn so found is the supplied link's: at a link of count three the same products give three quarter
 turns. That is said in words and not typed here.
statement: in words.
 1. The first way's six ticks, read from the side against the axis to the side with it, times the same read the
    other way, added to the two in the other order, is eight times the quarter turn on that way's two parts.
 2. So the common quarter turn of the joint is an eighth of that sum of products of the first way's six ticks,
    each read by its makings.
 3. So the common quarter turn lies in the real algebra of the other actions at a place with the link.
 4. So the actions at a place with the link, each read by a making, with the common quarter turn left out,
    generate every complex map of the joint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged.
-/
import Definitions.Def_APFOne_TheOneWorldsActionsAtAPlaceWithTheLinkLeavingOutTheCommonQuarterTurn
import Theorems.Thm_APFOne_with_one_link_of_count_one_K2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world_for_one_way_and_the_joint_from_the_worlds_own_words

set_option autoImplicit false
open Matrix Complex APFSib.Place

namespace APFOne.WithTheLink

theorem the_two_reads_of_six_ticks_across_the_sides_multiply_to_eight_i :
    (sideM true * Fmat * sideM false) * (sideM false * Fmat * sideM true) +
        (sideM false * Fmat * sideM true) * (sideM true * Fmat * sideM false) =
      (8 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [side_F_side_one, side_F_side_ten]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [single, Matrix.mul_apply, Complex.ext_iff] <;> norm_num

theorem firstM_one : firstM (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [firstM, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]

theorem with_one_link_of_count_one_the_common_quarter_turn_is_an_eighth_of_two_products_of_six_ticks_read_by_makings :
    quarterM = ((1 / 8 : ℝ) : ℂ) • ((makingM true true * firstM Fmat * makingM true false) *
        (makingM true false * firstM Fmat * makingM true true) +
      (makingM true false * firstM Fmat * makingM true true) *
        (makingM true true * firstM Fmat * makingM true false)) := by
  simp only [makingM]
  rw [← firstM_mul, ← firstM_mul, ← firstM_mul, ← firstM_mul, ← firstM_mul, ← firstM_mul, ← firstM_add,
    the_two_reads_of_six_ticks_across_the_sides_multiply_to_eight_i, firstM_smul, firstM_one, smul_smul, quarterM]
  congr 1
  push_cast
  ring

theorem quarter_mem_noQ : quarterM ∈ Algebra.adjoin ℝ atAPlaceWithTheLinkNoQuarter := by
  have hw : ∀ s, makingM true s * firstM Fmat ∈ Algebra.adjoin ℝ atAPlaceWithTheLinkNoQuarter :=
    fun s => Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  have hm : ∀ s, makingM true s ∈ Algebra.adjoin ℝ atAPlaceWithTheLinkNoQuarter :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  rw [with_one_link_of_count_one_the_common_quarter_turn_is_an_eighth_of_two_products_of_six_ticks_read_by_makings,
    show ((1 / 8 : ℝ) : ℂ) • ((makingM true true * firstM Fmat * makingM true false) *
        (makingM true false * firstM Fmat * makingM true true) +
      (makingM true false * firstM Fmat * makingM true true) *
        (makingM true true * firstM Fmat * makingM true false)) = (1 / 8 : ℝ) • ((makingM true true * firstM Fmat * makingM true false) *
        (makingM true false * firstM Fmat * makingM true true) +
      (makingM true false * firstM Fmat * makingM true true) *
        (makingM true true * firstM Fmat * makingM true false)) from rfl]
  refine Subalgebra.smul_mem _ (Subalgebra.add_mem _ ?_ ?_) _
  · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hw true) (hm false))
      (Subalgebra.mul_mem _ (hw false) (hm true))
  · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hw false) (hm true))
      (Subalgebra.mul_mem _ (hw true) (hm false))

theorem with_one_link_of_count_one_clause_4_holds_with_no_quarter_turn_among_the_actions :
    Algebra.adjoin ℝ atAPlaceWithTheLinkNoQuarter = ⊤ := by
  rw [eq_top_iff, ← with_one_link_of_count_one_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint]
  refine Algebra.adjoin_le fun M hM => ?_
  rcases hM with h | h | h | h | h | h | h
  · exact Algebra.subset_adjoin (Or.inl h)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl h))
  · rw [h]; exact quarter_mem_noQ
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl h)))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end APFOne.WithTheLink
