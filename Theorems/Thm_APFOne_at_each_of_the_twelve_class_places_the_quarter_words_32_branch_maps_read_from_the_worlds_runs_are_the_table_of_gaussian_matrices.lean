/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_at_each_of_the_twelve_class_places_the_quarter_words_32_branch_maps_read_from_the_worlds_runs_are_the_table_of_gaussian_matrices
title: At each of the twelve class places, with the partner holding Sib's quarter coin, the quarter word's 32 branch maps, read from the world's runs, are the table of Gaussian matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". This seat's pass 296 (row
 151: miss_cC_P_side_offset and succ_cC_P_side_offset_ahead and _behind, each branch for every number) and pass 297's
 Def (quarterK1, qwKtab). Sib's raw Thm (row 153: branchMap_of_post, cpart_e1, cpart_e2).
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (branchMap_eq_of_post, branchMapSecond_of_post) If at every number a run leaves the carrier's two parts as M on
    the number's two parts, read on the partner's side, its branchMap is M; if it leaves the partner's two parts so,
    read on the carrier's side, its branchMapSecond is M.
 2. (quarterK1_class_cC_xy0) At each context C and class place (x, y, 0), with the partner holding Sib's coin there,
    quarterK1 is qwKtab C x y at every one of the 32 branches.
note: Each case is pass 296's branch theorem for that branch. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Theorems.Thm_APFOne_under_the_tube_form_from_context_1_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number
import Theorems.Thm_APFOne_under_the_tube_form_from_context_2_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number
import Theorems.Thm_APFSib_the_one_worlds_raw_clean_gadget_and_x_reading_their_branch_maps_from_the_worlds_runs_sum_to_one_once_scaled_and_each_branch_has_the_turns_or_the_readings_shape

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord
open APFBridge
open scoped Matrix

namespace APFOne.QuarterRaw

/-! ## 1. Branch maps from the post-numbers -/

/-- If at every number a run leaves the carrier's two parts as M on the number's two parts, read on the partner's
side, its branch map is M. -/
theorem branchMap_eq_of_post (run : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 : V3) (s2 : Bool) (M : M2)
    (H : ∀ v : Num4, ![cpart s2 (run v q1 q2).1, cpart s2 (run v q1 q2).2] = M *ᵥ vec v) :
    branchMap run q1 q2 s2 = M := by
  have h := branchMap_of_post run q1 q2 s2 1 M (fun v => by rw [one_smul]; exact H v)
  rwa [one_smul] at h

/-- If at every number a run leaves the partner's two parts as M on the number's two parts, read on the carrier's
side, its branch map read on the partner's parts is M. -/
theorem branchMapSecond_of_post (run : Num4 → APFPaper6.TwoWaysGrid.JField) (qp qc : V3) (s1 : Bool) (M : M2)
    (H : ∀ v : Num4, vec (if s1 then (run v qp qc).1 else (run v qp qc).2) = M *ᵥ vec v) :
    branchMapSecond run qp qc s1 = M := by
  have h1 := H e1
  have h2 := H e2
  simp only [vec] at h1 h2
  rw [cpart_e1.1, cpart_e1.2] at h1
  rw [cpart_e2.1, cpart_e2.2] at h2
  ext i j
  fin_cases i <;> fin_cases j
  · have := congrFun h1 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMapSecond, this]
  · have := congrFun h2 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMapSecond, this]
  · have := congrFun h1 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMapSecond, this]
  · have := congrFun h2 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMapSecond, this]

/-! ## 2. At the twelve class places, the maps are the table -/

/-- At context 0 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c0_000 (j : Fin 32) : quarterK1 0 ⟨0, 0, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 0 0 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, -1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, -1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, 1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, 1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_same_p1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, -1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, -1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, 1⟩ ⟨0, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, 1⟩ ⟨0, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_000_opp_p1_0_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_same_p1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_000_opp_p1_p2_p1 v).2)

/-- At context 0 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, -1⟩: the 32 maps are the table. -/
theorem quarterK1_class_c0_100 (j : Fin 32) : quarterK1 0 ⟨1, 0, 0⟩ ⟨0, 1, 0, -1⟩ j = qwKtab 0 1 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 0, -1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 0, -1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 0, 1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 0, 1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 0, -1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 0, -1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 0, 1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 0, 1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_same_p1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 0, -1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 0, -1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 0, 1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 0, 1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 0, -1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 0, -1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 0, 1⟩ ⟨1, 0, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 0, 1⟩ ⟨1, 0, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_100_opp_p1_0_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, -2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, -2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 2, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨0, 2, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, -2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, -2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 2, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ true v ⟨0, 1, 0, -1⟩) ⟨2, 2, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_same_p1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, -2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, -2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 2, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨0, 2, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, -2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, -2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 2, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 0, 0⟩ false v ⟨0, 1, 0, -1⟩) ⟨2, 2, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_100_opp_p1_p2_p1 v).2)

/-- At context 0 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c0_010 (j : Fin 32) : quarterK1 0 ⟨0, 1, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 0 0 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_same_p1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨0, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨0, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_010_opp_p1_0_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 3, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 3, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 3, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 3, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_same_p1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 3, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 3, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 3, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 3, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_010_opp_p1_p2_p1 v).2)

/-- At context 0 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨-1, 0, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c0_110 (j : Fin 32) : quarterK1 0 ⟨1, 1, 0⟩ ⟨-1, 0, 1, 0⟩ j = qwKtab 0 1 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 1, -1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 1, -1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 1, 1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 1, 1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 1, -1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 1, -1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 1, 1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 1, 1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_same_p1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 1, -1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_m1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 1, -1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_m1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 1, 1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_m1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 1, 1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_m1_0_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 1, -1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_p1_0_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 1, -1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_p1_0_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 1, 1⟩ ⟨1, 1, 1⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_p1_0_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 1, 1⟩ ⟨1, 1, -1⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c0_110_opp_p1_0_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, -1, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, -1, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 3, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨0, 3, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, -1, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, -1, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 3, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ true v ⟨-1, 0, 1, 0⟩) ⟨2, 3, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_same_p1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, -1, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_m1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, -1, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_m1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 3, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_m1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨0, 3, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_m1_p2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, -1, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_p1_m2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, -1, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_p1_m2_p1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 3, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_p1_p2_m1 v).2)
  · show branchMapSecond (fun v => qwFour 0 ⟨1, 1, 0⟩ false v ⟨-1, 0, 1, 0⟩) ⟨2, 3, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c0_110_opp_p1_p2_p1 v).2)

/-- At context 1 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c1_000 (j : Fin 32) : quarterK1 1 ⟨0, 0, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 1 0 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_same_p1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_000_opp_p1_p1_0_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_same_p1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, -2⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 2⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_000_opp_p1_p1_p2 v).2)

/-- At context 1 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c1_100 (j : Fin 32) : quarterK1 1 ⟨1, 0, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 1 1 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_same_p1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, 0⟩ ⟨2, 0, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, 0⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_100_opp_p1_p1_0_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_same_p1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, -2⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, 2⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_100_opp_p1_p1_p2 v).2)

/-- At context 1 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c1_010 (j : Fin 32) : quarterK1 1 ⟨0, 1, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 1 0 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_same_p1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, 0⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, 0⟩ ⟨-1, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_010_opp_p1_p1_0_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 0, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 2, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_same_p1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 0, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 2, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 0, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, -2⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨0, 1, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 2, 2⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_010_opp_p1_p1_p2 v).2)

/-- At context 1 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨-1, 0, 0, 1⟩: the 32 maps are the table. -/
theorem quarterK1_class_c1_110 (j : Fin 32) : quarterK1 1 ⟨1, 1, 0⟩ ⟨-1, 0, 0, 1⟩ j = qwKtab 1 1 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_same_p1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_m1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_m1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_m1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_m1_p1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_p1_m1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_p1_m1_0_behind v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 0⟩ ⟨2, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_p1_p1_0_ahead v).2.2)
  · show branchMap (fun v => qwMeet 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 0⟩ ⟨0, 1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c1_110_opp_p1_p1_0_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 0, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 2, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 0, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 2, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ true v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_same_p1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 0, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_m1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 0, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_m1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 2, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_m1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨0, 2, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_m1_p1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 0, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_p1_m1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 0, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_p1_m1_p2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 2, -2⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_p1_p1_m2 v).2)
  · show branchMapSecond (fun v => qwFour 1 ⟨1, 1, 0⟩ false v ⟨-1, 0, 0, 1⟩) ⟨2, 2, 2⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c1_110_opp_p1_p1_p2 v).2)

/-- At context 2 and the class place ⟨0, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c2_000 (j : Fin 32) : quarterK1 2 ⟨0, 0, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 2 0 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, -1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, -1, 1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, -1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨0, 1, 1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_same_0_p1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, -1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, -1, 1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, -1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨0, 1, 1⟩ ⟨0, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_000_opp_0_p1_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, -1, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨2, 1, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_same_p2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, -1, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, -1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨2, 1, 1⟩ ⟨0, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_000_opp_p2_p1_p1 v).2)

/-- At context 2 and the class place ⟨1, 0, 0⟩, with the partner holding Sib's coin ⟨0, 1, 1, 0⟩: the 32 maps are the table. -/
theorem quarterK1_class_c2_100 (j : Fin 32) : quarterK1 2 ⟨1, 0, 0⟩ ⟨0, 1, 1, 0⟩ j = qwKtab 2 1 0 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_same_0_p1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, -1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, -1, 1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, -1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_100_opp_0_p1_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨3, -1, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨3, -1, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨3, 1, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩) ⟨3, 1, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_same_p2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨3, -1, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨3, -1, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨3, 1, -1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩) ⟨3, 1, 1⟩ ⟨1, 0, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_100_opp_p2_p1_p1 v).2)

/-- At context 2 and the class place ⟨0, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, 1⟩: the 32 maps are the table. -/
theorem quarterK1_class_c2_010 (j : Fin 32) : quarterK1 2 ⟨0, 1, 0⟩ ⟨0, 1, 0, 1⟩ j = qwKtab 2 0 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 0, -1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 0, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 0, 1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 2, -1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 2, 1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨0, 2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_same_0_p1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 0, -1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 0, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 0, 1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 2, -1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 2, -1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 2, 1⟩ ⟨0, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨0, 2, 1⟩ ⟨0, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_010_opp_0_p1_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨2, 0, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨2, 0, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨2, 2, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨2, 2, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_same_p2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨2, 0, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨2, 0, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨2, 2, -1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨2, 2, 1⟩ ⟨0, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_010_opp_p2_p1_p1 v).2)

/-- At context 2 and the class place ⟨1, 1, 0⟩, with the partner holding Sib's coin ⟨0, 1, 0, 1⟩: the 32 maps are the table. -/
theorem quarterK1_class_c2_110 (j : Fin 32) : quarterK1 2 ⟨1, 1, 0⟩ ⟨0, 1, 0, 1⟩ j = qwKtab 2 1 1 j := by
  fin_cases j
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 0, -1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 0, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 0, 1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 0, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 2, -1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 2, 1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨1, 2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_same_0_p1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 0, -1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_m1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 0, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_m1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 0, 1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_m1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 0, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_m1_p1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 2, -1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_p1_m1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 2, -1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_p1_m1_behind v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 2, 1⟩ ⟨1, 2, 0⟩ true = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_p1_p1_ahead v).2.2)
  · show branchMap (fun v => qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨1, 2, 1⟩ ⟨1, 0, 0⟩ false = _
    exact branchMap_eq_of_post _ _ _ _ _ (fun v => (succ_c2_110_opp_0_p1_p1_behind v).2.2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨3, 0, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨3, 0, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨3, 2, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩) ⟨3, 2, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_same_p2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_m2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_m2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_m2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩ false = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_m2_p1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨3, 0, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_p2_m1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨3, 0, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_p2_m1_p1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨3, 2, -1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_p2_p1_m1 v).2)
  · show branchMapSecond (fun v => qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩) ⟨3, 2, 1⟩ ⟨1, 1, 0⟩ true = _
    exact branchMapSecond_of_post _ _ _ _ _ (fun v => (miss_c2_110_opp_p2_p1_p1 v).2)

end APFOne.QuarterRaw
