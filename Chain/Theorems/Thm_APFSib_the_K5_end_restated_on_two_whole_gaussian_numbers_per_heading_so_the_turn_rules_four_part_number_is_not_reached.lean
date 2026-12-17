/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_K5_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached
title: The K5 end, restated on two whole Gaussian numbers per heading: the turn rule's four-part number is not reached
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)). FROM
 the K5 end (row 2254, APFSib.TheK5End), by the table, in APFSib.TheK5EndOnTwoGaussianNumbers. Beyond the table: cpart
 is the restated one, named in full, and the world's moves on the rank-one matrix are the restated theorem, named in
 full.
status: PROVED (standard axioms).
statement: the same seven parts as row 2254, word for word under the table.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFTwoG_the_worlds_moves_of_a_way_on_its_rank_one_matrix_on_the_two_gaussian_number
import Theorems.Thm_APFTwoG_the_turns_factor_two_is_unseen_on_the_two_gaussian_number
import Theorems.Thm_APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence

set_option autoImplicit false

namespace APFSib.TheK5EndOnTwoGaussianNumbers

open APFTwoG APFOne.Choi APFSib.Place APFSib.KFiveTarget APFSib.TheKFiveStep APFTwoG.KFiveReading APFTwoG.TheTurnsScale
  APFSib.TheFoldFromTheRule APFOccupant.Crossings Matrix Complex APFPaper6.TurnRule3

/-- **The K5 end, restated on two whole Gaussian numbers per heading.** -/
theorem the_K5_end :
    -- 1. clauses 29 to 32, by the maps the world's moves force
    K5Target {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ |
        ∃ W ∈ ({relayM, I • (1 : Matrix (Fin 2) (Fin 2) ℂ)} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
          ∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))} outcomes ∧
    -- 2. forced
    (∀ (W : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))) ↔ Φ = conjL W) ∧
    -- 3. the world's own moves of a way on its rank-one matrix
    (∀ (q : NumG) (s : Bool),
      conjL relayM (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
        vecMulVec (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay q)) (star (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay q))) ∧
      outcomes s (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
        vecMulVec (APFTwoG.Place.cpart (APFTwoG.MarkWorld.partOn s q)) (star (APFTwoG.Place.cpart (APFTwoG.MarkWorld.partOn s q))) ∧
      conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
        vecMulVec (APFTwoG.Place.cpart ⟨-q.x, q.r, -q.z, q.y⟩) (star (APFTwoG.Place.cpart ⟨-q.x, q.r, -q.z, q.y⟩))) ∧
    -- 4. record 218's reading, derived
    (∀ u v : Fin 2 → ℂ, vecMulVec u (star u) = vecMulVec v (star v) → ∃ c : ℂ, c * star c = 1 ∧ u = c • v) ∧
    (∀ (g : Fin 3) (rec : APFTwoG.MarkWorld.Rc → Bool) (u v : NumG),
      vecMulVec (APFTwoG.Place.cpart u) (star (APFTwoG.Place.cpart u)) = vecMulVec (APFTwoG.Place.cpart v) (star (APFTwoG.Place.cpart v)) →
      APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) (rec, u) =
        APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) (rec, v)) ∧
    -- 5. call 37's scale, derived
    (∀ (g : Fin 3) (x : APFTwoG.MarkWorld.St),
      trace (vecMulVec (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay x.2)) (star (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay x.2)))) =
        trace (vecMulVec (APFTwoG.Place.cpart (gmulSt 1 1 x).2) (star (APFTwoG.Place.cpart (gmulSt 1 1 x).2))) ∧
      APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) (gmulSt 1 1 x) =
        APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) x) ∧
    -- 6. one measurement
    ((∀ s : Bool, (sideM s)ᴴ = sideM s ∧ sideM s * sideM s = sideM s) ∧ sideM true + sideM false = 1) ∧
    -- 7. the joint is the fold
    (∀ β : GaussianInt → GaussianInt → GaussianInt,
      (∀ x y w, β (x + y) w = β x w + β y w) → (∀ z x y, β z (x + y) = β z x + β z y) →
      (∀ u v w, β (u + iG * v) w = β u w + iG * β v w) → (∀ z u v, β z (u + iG * v) = β z u + iG * β z v) →
      ∀ z w, β z w = β 1 1 * (z * w)) :=
  ⟨the_K5_target_is_met_by_the_maps_the_ways_moves_force,
    a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation,
    APFTwoG.TheKFiveStep.the_worlds_moves_of_a_way_on_its_rank_one_matrix,
    the_rank_one_matrix_reads_a_number_up_to_a_common_phase,
    numbers_with_one_rank_one_matrix_are_one_object,
    the_turns_factor_two_is_unseen,
    a_makings_two_side_matrices_are_self_adjoint_idempotent_and_add_to_one,
    fun β hadd1 hadd2 hR1 hR2 => a_pairing_that_keeps_the_one_rule_in_each_way_is_the_product β hadd1 hadd2 hR1 hR2⟩

end APFSib.TheK5EndOnTwoGaussianNumbers
