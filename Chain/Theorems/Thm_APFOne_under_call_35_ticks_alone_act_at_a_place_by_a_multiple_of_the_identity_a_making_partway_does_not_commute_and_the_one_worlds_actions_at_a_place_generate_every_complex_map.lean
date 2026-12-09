/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_under_call_35_ticks_alone_act_at_a_place_by_a_multiple_of_the_identity_a_making_partway_does_not_commute_and_the_one_worlds_actions_at_a_place_generate_every_complex_map
title: K2's clause 4 at a place of the one world, under call 35. Six ticks of a way alone, read at their start, act there by minus four i, so they commute with every making; six ticks with a making partway act at the start by a map of rank one that does not commute with the making there; and with them, the one world's actions at a place generate every complex map of the joint, with a + b times the common quarter turn as all that commutes with them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 10:13 Pacific: "yes, a word's action at a place" means the
 word followed by a making at that place. proceed." (RULING_call_35_..._2026-11-27). Sib's pointer of 10:06
 (MSG_065), recomputed first by this seat's own script outside Lean; only what is typed here is claimed.
 Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin. Sib's K2 at a place (toC,
 firstM, secondM, sideM, makingM, quarterM, unit_eq, and what commutes with every fragment). The one world's
 grid fragments (Def_APFPaper6_TheTieAsAWord). Sib's tick through links at even links.
status: Every statement is about the SUPPLIED one world and its supplied fragments, at the origin, for the two
 words named. Nothing is derived from the inputs. The action of a word is its field map, read off and made at
 the place, as call 35 rules; whether a word can run at a given state is the world's own condition and is
 not typed here.
statement: in words.
 1. Steps along each axis, ahead and behind, written out.
 2. Six ticks of one way alone, from what is held at the origin, leave there minus four i times it.
 3. As a matrix on the two parts, that is minus four i times the identity, so it commutes with every map.
 4. Six ticks with a making partway, from what is held at the origin, leave there Anum of it.
 5. As a matrix on the two parts, that is Amat.
 6. Amat does not commute with the making on the side with the axis, and its columns are in proportion, so
    it has rank one.
 7. So under call 35, what is held against the axis at the start is found with the axis there after that
    word, while nothing held with the axis alone is found against it: the word's action does not keep the
    sides apart.
 8. The making on the side with the axis, Amat, then the making against it is twice a matrix unit; the other
    way round is minus twice the other unit.
 9. A making by the first way of the joint keeps, in the first way's own two parts at each place of the
    second way, the side it gains. Each way's tick and making act on its own two parts at each place of the
    other way as one way's tick and making do; and a joint held at one pair of places has, at that pair, its
    own two parts.
 10. So the first way's word with a making partway acts at the origin on a joint held there by the first
     way's matrix Amat, and the second way's by the second way's matrix Amat.
 11. The one world's tick of either way and making of either way act on its field by the grid's tick and
     making; in the quarter-turn one world at even links, the tick does too.
 12. Under call 35 the one world's actions at a place generate every complex map of the joint, over the
     reals.
 13. What commutes with all of them is a real number plus a real multiple of the common quarter turn.
 14. The four together: the closed word of ticks alone commutes, the word with a making partway does not,
     the actions generate everything, and the centre is a + b times the quarter turn.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here is a gauge group or a
 field.
-/
import Definitions.Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin
import Theorems.Thm_APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFOne.AtAPlace

theorem ahead_zero_eq (p : V3) : ahead 0 p = ⟨p.x + 1, p.y, p.z⟩ := rfl
theorem ahead_one_eq (p : V3) : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
theorem ahead_two_eq (p : V3) : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl
theorem behind_zero_eq (p : V3) : behind 0 p = ⟨p.x - 1, p.y, p.z⟩ := rfl
theorem behind_one_eq (p : V3) : behind 1 p = ⟨p.x, p.y - 1, p.z⟩ := rfl
theorem behind_two_eq (p : V3) : behind 2 p = ⟨p.x, p.y, p.z - 1⟩ := rfl

theorem six_ticks_alone_act_at_the_origin_by_minus_four_i (v : Num4) :
    ticksAlone (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = ⟨4 * v.x, -4 * v.r, 4 * v.z, -4 * v.y⟩ := by
  simp only [ticksAlone, tickField, ahead_zero_eq, ahead_one_eq, ahead_two_eq, behind_zero_eq, behind_one_eq,
    behind_two_eq, onlyAt, APFPaper6.MarkWorld.relay, V3.mk.injEq]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cpart_six (v : Num4) :
    cpart ⟨4 * v.x, -4 * v.r, 4 * v.z, -4 * v.y⟩ = (-4 * I) • cpart v := by
  funext i
  fin_cases i <;> simp [cpart, Complex.ext_iff]

theorem a_making_partway_acts_at_the_origin_by_Anum (v : Num4) :
    makingPartway (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩ = Anum v := by
  simp only [makingPartway, makeAt, tickField, ahead_zero_eq, ahead_one_eq, ahead_two_eq, behind_zero_eq,
    behind_one_eq, behind_two_eq, onlyAt, APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.partOn, V3.mk.injEq,
    Anum]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem cpart_Anum (v : Num4) : cpart (Anum v) = Amat *ᵥ cpart v := by
  funext i
  fin_cases i
  all_goals simp [cpart, Anum, Amat, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff]
  all_goals ring

theorem ticks_alone_act_at_the_origin_by_minus_four_i_times_the_identity (v : Num4) :
    cpart (ticksAlone (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = ((-4 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ cpart v ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Commute ((-4 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) M := by
  refine ⟨?_, fun M => (Commute.one_left M).smul_left _⟩
  rw [six_ticks_alone_act_at_the_origin_by_minus_four_i, cpart_six, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem under_call_35_the_word_with_a_making_partway_does_not_keep_the_sides_apart :
    actionAt ⟨0, 0, 0⟩ true makingPartway ⟨0, 0, 1, 0⟩ = ⟨2, 0, 0, 0⟩ ∧
      actionAt ⟨0, 0, 0⟩ false makingPartway ⟨1, 0, 0, 0⟩ = ⟨0, 0, -2, 0⟩ ∧
      actionAt ⟨0, 0, 0⟩ true makingPartway (APFPaper6.MarkWorld.partOn true ⟨0, 0, 1, 0⟩) = ⟨0, 0, 0, 0⟩ := by
  simp only [actionAt, a_making_partway_acts_at_the_origin_by_Anum, Anum, APFPaper6.MarkWorld.partOn]
  norm_num

theorem Amat_does_not_commute_with_the_making : ¬ Commute Amat (sideM true) := by
  intro h
  have := congrFun (congrFun h.eq 1) 0
  simp [Amat, sideM, ix, Matrix.mul_apply, single] at this

theorem Amat_columns_are_in_proportion : Amat 0 0 * Amat 1 1 - Amat 0 1 * Amat 1 0 = 0 := by
  simp [Amat]; ring_nf; simp

theorem side_A_side_one : sideM true * Amat * sideM false = (2 : ℂ) • single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Amat, Matrix.mul_apply, single]

theorem side_A_side_ten : sideM false * Amat * sideM true = (-2 : ℂ) • single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Amat, Matrix.mul_apply, single]


theorem swapJ_gainFirst (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWays.gainFirst s J) =
      (APFPaper6.MarkWorld.partOn s (APFPaper6.TwoWaysGrid.swapJ J).1,
        APFPaper6.MarkWorld.partOn s (APFPaper6.TwoWaysGrid.swapJ J).2) := by
  cases s <;> rfl

theorem column_of_tickFirst (k : Fin 3) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.tickFirst k Ψ p q)).1) =
        tickField k (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) ∧
      (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.tickFirst k Ψ p q)).2) =
        tickField k (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
  constructor <;> funext p <;> simp only [APFPaper6.TwoWaysGrid.tickFirst, APFSib.Links.swapJ_swapJ]

theorem column_of_madeFirstF (r : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeFirstF r s Ψ p q)).1) =
        makeAt r s (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) ∧
      (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeFirstF r s Ψ p q)).2) =
        makeAt r s (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
  have z : APFPaper6.TwoWaysGrid.swapJ APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := rfl
  constructor <;> funext p <;> by_cases h : p = r
  · subst h; simp only [APFPaper6.TwoWaysGrid.madeFirstF, makeAt, onlyAt, if_true, swapJ_gainFirst]
  · simp only [APFPaper6.TwoWaysGrid.madeFirstF, makeAt, onlyAt, h, if_false, z]; rfl
  · subst h; simp only [APFPaper6.TwoWaysGrid.madeFirstF, makeAt, onlyAt, if_true, swapJ_gainFirst]
  · simp only [APFPaper6.TwoWaysGrid.madeFirstF, makeAt, onlyAt, h, if_false, z]; rfl

theorem column_of_onlyAtJ (q0 : V3) (J : APFPaper6.TwoWays.Joint2) :
    (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ q0 J p q0)).1) =
        onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWaysGrid.swapJ J).1 ∧
      (fun p => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ q0 J p q0)).2) =
        onlyAt ⟨0, 0, 0⟩ (APFPaper6.TwoWaysGrid.swapJ J).2 := by
  constructor <;> funext p <;> by_cases h : p = ⟨0, 0, 0⟩ <;>
    simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]

theorem the_first_ways_word_with_a_making_partway_acts_at_the_origin_column_by_column
    (q0 : V3) (J : APFPaper6.TwoWays.Joint2) :
    jointPartwayFirst (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ q0 J) ⟨0, 0, 0⟩ q0 =
      APFPaper6.TwoWaysGrid.swapJ (Anum (APFPaper6.TwoWaysGrid.swapJ J).1, Anum (APFPaper6.TwoWaysGrid.swapJ J).2) := by
  have key : ∀ Ψ : APFPaper6.TwoWaysGrid.JField,
      jointPartwayFirst Ψ ⟨0, 0, 0⟩ q0 = APFPaper6.TwoWaysGrid.swapJ
        (makingPartway (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q0)).1) ⟨0, 0, 0⟩,
          makingPartway (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q0)).2) ⟨0, 0, 0⟩) := by
    intro Ψ
    rw [← APFSib.Links.swapJ_swapJ (jointPartwayFirst Ψ ⟨0, 0, 0⟩ q0)]
    congr 1
  rw [key, (column_of_onlyAtJ q0 J).1, (column_of_onlyAtJ q0 J).2, a_making_partway_acts_at_the_origin_by_Anum,
    a_making_partway_acts_at_the_origin_by_Anum]

theorem the_second_ways_word_with_a_making_partway_acts_at_the_origin_column_by_column
    (p0 : V3) (J : APFPaper6.TwoWays.Joint2) :
    jointPartwaySecond (APFPaper6.TwoWaysGrid.onlyAtJ p0 ⟨0, 0, 0⟩ J) p0 ⟨0, 0, 0⟩ = (Anum J.1, Anum J.2) := by
  have e1 : (fun q => (APFPaper6.TwoWaysGrid.onlyAtJ p0 ⟨0, 0, 0⟩ J p0 q).1) = onlyAt ⟨0, 0, 0⟩ J.1 := by
    funext q; by_cases h : q = ⟨0, 0, 0⟩ <;>
      simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.zeroJ]
  have e2 : (fun q => (APFPaper6.TwoWaysGrid.onlyAtJ p0 ⟨0, 0, 0⟩ J p0 q).2) = onlyAt ⟨0, 0, 0⟩ J.2 := by
    funext q; by_cases h : q = ⟨0, 0, 0⟩ <;>
      simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.zeroJ]
  have key : ∀ Ψ : APFPaper6.TwoWaysGrid.JField,
      jointPartwaySecond Ψ p0 ⟨0, 0, 0⟩ =
        (makingPartway (fun q => (Ψ p0 q).1) ⟨0, 0, 0⟩, makingPartway (fun q => (Ψ p0 q).2) ⟨0, 0, 0⟩) := by
    intro Ψ
    rfl
  rw [key, e1, e2, a_making_partway_acts_at_the_origin_by_Anum, a_making_partway_acts_at_the_origin_by_Anum]

theorem toC_second (J : APFPaper6.TwoWays.Joint2) :
    toC (Anum J.1, Anum J.2) = secondM Amat *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, secondM, Amat, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ext_iff,
      Anum, Matrix.one_apply] <;> ring

theorem toC_first (J : APFPaper6.TwoWays.Joint2) :
    toC (APFPaper6.TwoWaysGrid.swapJ (Anum (APFPaper6.TwoWaysGrid.swapJ J).1, Anum (APFPaper6.TwoWaysGrid.swapJ J).2)) =
      firstM Amat *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, firstM, Amat, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ext_iff,
      Anum, APFPaper6.TwoWaysGrid.swapJ, Matrix.one_apply] <;> ring


theorem quarter_mem35 : quarterM ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 :=
  Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))

theorem complex_smul_mem35 (c : ℂ) {M : Matrix Ix Ix ℂ} (hM : M ∈ Algebra.adjoin ℝ atAPlaceUnderCall35) :
    c • M ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 := by
  have e : c • M = c.re • M + c.im • (quarterM * M) := by
    ext i j
    simp [quarterM, Complex.ext_iff]
    ring
  rw [e]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ quarter_mem35 hM) _)

theorem first_unit_mem35 (a c : Fin 2) : firstM (single a c 1) ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 := by
  have hP : ∀ s, firstM (sideM s) ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  have hA : firstM Amat ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  fin_cases a <;> fin_cases c
  · exact hP true
  · have e : firstM (single 0 1 1) = (1 / 2 : ℂ) • (firstM (sideM true) * firstM Amat * firstM (sideM false)) := by
      rw [← firstM_mul, ← firstM_mul, side_A_side_one, ← firstM_smul, smul_smul]; norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem35 _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) hA) (hP false))
  · have e : firstM (single 1 0 1) = (-1 / 2 : ℂ) • (firstM (sideM false) * firstM Amat * firstM (sideM true)) := by
      rw [← firstM_mul, ← firstM_mul, side_A_side_ten, ← firstM_smul, smul_smul]; norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem35 _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) hA) (hP true))
  · exact hP false

theorem second_unit_mem35 (b d : Fin 2) : secondM (single b d 1) ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 := by
  have hP : ∀ s, secondM (sideM s) ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨false, s, rfl⟩)
  have hA : secondM Amat ∈ Algebra.adjoin ℝ atAPlaceUnderCall35 :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  fin_cases b <;> fin_cases d
  · exact hP true
  · have e : secondM (single 0 1 1) =
        (1 / 2 : ℂ) • (secondM (sideM true) * secondM Amat * secondM (sideM false)) := by
      rw [← secondM_mul, ← secondM_mul, side_A_side_one, ← secondM_smul, smul_smul]; norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem35 _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) hA) (hP false))
  · have e : secondM (single 1 0 1) =
        (-1 / 2 : ℂ) • (secondM (sideM false) * secondM Amat * secondM (sideM true)) := by
      rw [← secondM_mul, ← secondM_mul, side_A_side_ten, ← secondM_smul, smul_smul]; norm_num
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem35 _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) hA) (hP true))
  · exact hP false

theorem under_call_35_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint :
    Algebra.adjoin ℝ atAPlaceUnderCall35 = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine complex_smul_mem35 _ ?_
  rw [unit_eq]
  exact Subalgebra.mul_mem _ (first_unit_mem35 _ _) (second_unit_mem35 _ _)

theorem under_call_35_what_commutes_with_every_action_at_a_place_is_a_plus_b_times_the_quarter_turn
    (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atAPlaceUnderCall35, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ atAPlaceUnderCall35, Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_call_35_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint]
  trivial

theorem the_one_worlds_first_ways_tick_and_making_on_the_field (b : APFOne.MCtx) (c : APFPaper6.TiedGrid.Ctx)
    (p : V3) (s : Bool) (x : APFOne.St (c, b)) :
    (APFOne.act (.grid b (.tick1 c)) x).1.2 = APFPaper6.TwoWaysGrid.tickFirst (c.1 + 1) x.1.2 ∧
      (APFOne.act (.grid b (.tick2 c)) x).1.2 = APFPaper6.TwoWaysGrid.tickSecond (c.2 + 1) x.1.2 ∧
      (APFOne.act (.grid b (.mk c true p s)) x).1.2 = APFPaper6.TwoWaysGrid.madeFirstF p s x.1.2 ∧
      (APFOne.act (.grid b (.mk c false p s)) x).1.2 = APFPaper6.TwoWaysGrid.madeSecondF p s x.1.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem at_even_links_the_quarter_turn_one_worlds_ticks_act_on_the_field_by_the_grids
    (c : APFPaper6.TiedGrid.Ctx) (x : APFOne.Quarter.SQ) (h : x.2 = (fun _ _ => 0, fun _ _ => 0)) :
    (APFOne.Quarter.actQ (.tick1 c) x).1.2 = APFPaper6.TwoWaysGrid.tickFirst (c.1 + 1) x.1.2 ∧
      (APFOne.Quarter.actQ (.tick2 c) x).1.2 = APFPaper6.TwoWaysGrid.tickSecond (c.2 + 1) x.1.2 := by
  obtain ⟨y, L⟩ := x
  simp only at h
  subst h
  exact ⟨(APFSib.Links.at_even_links_each_ways_tick_through_links_is_its_tick _ _).2,
    (APFSib.Links.at_even_links_each_ways_tick_through_links_is_its_tick _ _).1⟩

theorem under_call_35_ticks_alone_commute_a_making_partway_does_not_and_the_one_worlds_actions_at_a_place_generate_everything :
    (∀ v : Num4, cpart (ticksAlone (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) =
      ((-4 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ cpart v) ∧
    (∀ v : Num4, cpart (makingPartway (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = Amat *ᵥ cpart v) ∧
    ¬ Commute Amat (sideM true) ∧
    (∀ (q0 : V3) (J : APFPaper6.TwoWays.Joint2),
      toC (jointPartwayFirst (APFPaper6.TwoWaysGrid.onlyAtJ ⟨0, 0, 0⟩ q0 J) ⟨0, 0, 0⟩ q0) = firstM Amat *ᵥ toC J) ∧
    (∀ (p0 : V3) (J : APFPaper6.TwoWays.Joint2),
      toC (jointPartwaySecond (APFPaper6.TwoWaysGrid.onlyAtJ p0 ⟨0, 0, 0⟩ J) p0 ⟨0, 0, 0⟩) = secondM Amat *ᵥ toC J) ∧
    Algebra.adjoin ℝ atAPlaceUnderCall35 = ⊤ ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceUnderCall35, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) :=
  ⟨fun v => (ticks_alone_act_at_the_origin_by_minus_four_i_times_the_identity v).1,
    fun v => by rw [a_making_partway_acts_at_the_origin_by_Anum, cpart_Anum],
    Amat_does_not_commute_with_the_making,
    fun q0 J => by rw [the_first_ways_word_with_a_making_partway_acts_at_the_origin_column_by_column, toC_first],
    fun p0 J => by rw [the_second_ways_word_with_a_making_partway_acts_at_the_origin_column_by_column, toC_second],
    under_call_35_the_one_worlds_actions_at_a_place_generate_every_complex_map_of_the_joint,
    under_call_35_what_commutes_with_every_action_at_a_place_is_a_plus_b_times_the_quarter_turn⟩

end APFOne.AtAPlace
