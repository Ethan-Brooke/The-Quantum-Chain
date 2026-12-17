/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196; offered as the K5 end of record)
name: APFSib_the_K5_end_clauses_29_to_32_met_by_the_maps_the_worlds_moves_force_record_218s_reading_and_call_37s_scale_derived_on_the_joint_of_the_fold
title: The K5 end: clauses 29 to 32 met by the maps the world's moves force, with record 218's reading and call 37's
 scale derived, on the joint of the fold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:49 Pacific: "yes", to "start on a K5 end the same way". Built on row 1660
 (the K5 step: a move's map on a way's matrices is forced to be its conjugation; the K5 target is met by the maps
 the world's moves force), row 1661 (Sib's K5 reading check), row 1589 (the target met by the supplied moves; a
 making's side matrices), the turn's-scale file beside this one, and Sib 541's fold from the one rule.
status: PROVED (standard axioms).
statement: in words. Of one way, its number two complex parts, its matrix the rank-one matrix they make; the joint
 of a way and its reference as the K4 end has it.
 1. (Clauses 29 to 32.) The maps the world's moves of a way (the turn and the knock) force on a way's matrices, with
    a making's two outcomes, meet the K5 target: the Choi corner tensor-faithful and full (29), the local identity
    extension (30), positivity at a reference of every finite type (31), the outcomes sharing out the trace and
    every move keeping it up to a positive scale (32).
 2. (Forced.) A linear map of a way's matrices does what a move does on every number's rank-one matrix exactly when
    it is the move's conjugation.
 3. The world's own moves of a way (the turn, a making's side, the knock) take a number's rank-one matrix to its
    moved number's.
 4. (Record 218's reading, derived.) The rank-one matrix reads a number exactly up to a common phase; and numbers
    with one rank-one matrix are one B01 object.
 5. (Call 37's scale, derived.) The turned number weighs what one plus i times the number weighs, and that multiple
    is one B01 object with the number: the turn's factor two is unseen.
 6. (One measurement.) A making's two side matrices are their own adjoints, each kept by doing it twice, and add to
    the identity.
 7. (The joint is the fold.) Every pairing of two ways' Gaussian numbers that adds in each way and keeps the one rule
    in each way's index is the product: the joint on which the Choi corner sits is the complex one.
note: What it takes, beyond the calculus: B01 (4, 5) and B06's capacity (the class InClass); the grid of one way, its
 rule and making (3, 7); call 8 as record 141 says it, for a way's number as Gaussian numbers; the scope of one way
 and its reference. Record 218 is a reading derived here (4) and does not count (record 147); call 37 is not taken
 (5). Not in it: a probability. Nothing here says a trace, a weight or a share is one; Born stays a bar. Offered as
 the K5 end of record: the count is the builder's, the check the Auditor's, the landing the author's word. Research
 row until then: not an installed count change (record 196). No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_K5_step_a_ways_number_read_up_to_a_common_phase_is_its_rank_one_matrix_and_a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation
import Theorems.Thm_APFSib_the_turns_factor_two_is_the_weight_of_one_plus_i_times_the_number_which_is_one_object_with_it_so_clause_32s_positive_scale_is_unseen
import Theorems.Thm_APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence

set_option autoImplicit false

namespace APFSib.TheK5End

open APFOne.Choi APFSib.Place APFSib.KFiveTarget APFSib.TheKFiveStep APFSib.KFiveReading APFSib.TheTurnsScale
  APFSib.TheFoldFromTheRule APFOccupant.Crossings Matrix Complex APFPaper6.TurnRule3

/-- **The K5 end.** -/
theorem the_K5_end :
    -- 1. clauses 29 to 32, by the maps the world's moves force
    K5Target {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ |
        ∃ W ∈ ({relayM, I • (1 : Matrix (Fin 2) (Fin 2) ℂ)} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
          ∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))} outcomes ∧
    -- 2. forced
    (∀ (W : Matrix (Fin 2) (Fin 2) ℂ) (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ v : Fin 2 → ℂ, Φ (vecMulVec v (star v)) = vecMulVec (W *ᵥ v) (star (W *ᵥ v))) ↔ Φ = conjL W) ∧
    -- 3. the world's own moves of a way on its rank-one matrix
    (∀ (q : Num4) (s : Bool),
      conjL relayM (vecMulVec (cpart q) (star (cpart q))) =
        vecMulVec (cpart (APFPaper6.MarkWorld.relay q)) (star (cpart (APFPaper6.MarkWorld.relay q))) ∧
      outcomes s (vecMulVec (cpart q) (star (cpart q))) =
        vecMulVec (cpart (APFPaper6.MarkWorld.partOn s q)) (star (cpart (APFPaper6.MarkWorld.partOn s q))) ∧
      conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (vecMulVec (cpart q) (star (cpart q))) =
        vecMulVec (cpart ⟨-q.x, q.r, -q.z, q.y⟩) (star (cpart ⟨-q.x, q.r, -q.z, q.y⟩))) ∧
    -- 4. record 218's reading, derived
    (∀ u v : Fin 2 → ℂ, vecMulVec u (star u) = vecMulVec v (star v) → ∃ c : ℂ, c * star c = 1 ∧ u = c • v) ∧
    (∀ (g : Fin 3) (rec : APFPaper6.MarkWorld.Rc → Bool) (u v : Num4),
      vecMulVec (cpart u) (star (cpart u)) = vecMulVec (cpart v) (star (cpart v)) →
      APFB01.physicalClass (APFPaper6.MarkWorld.InClass g) (rec, u) =
        APFB01.physicalClass (APFPaper6.MarkWorld.InClass g) (rec, v)) ∧
    -- 5. call 37's scale, derived
    (∀ (g : Fin 3) (x : APFPaper6.MarkWorld.St),
      trace (vecMulVec (cpart (APFPaper6.MarkWorld.relay x.2)) (star (cpart (APFPaper6.MarkWorld.relay x.2)))) =
        trace (vecMulVec (cpart (gmulSt 1 1 x).2) (star (cpart (gmulSt 1 1 x).2))) ∧
      APFB01.physicalClass (APFPaper6.MarkWorld.InClass g) (gmulSt 1 1 x) =
        APFB01.physicalClass (APFPaper6.MarkWorld.InClass g) x) ∧
    -- 6. one measurement
    ((∀ s : Bool, (sideM s)ᴴ = sideM s ∧ sideM s * sideM s = sideM s) ∧ sideM true + sideM false = 1) ∧
    -- 7. the joint is the fold
    (∀ β : GaussianInt → GaussianInt → GaussianInt,
      (∀ x y w, β (x + y) w = β x w + β y w) → (∀ z x y, β z (x + y) = β z x + β z y) →
      (∀ u v w, β (u + iG * v) w = β u w + iG * β v w) → (∀ z u v, β z (u + iG * v) = β z u + iG * β z v) →
      ∀ z w, β z w = β 1 1 * (z * w)) :=
  ⟨the_K5_target_is_met_by_the_maps_the_ways_moves_force,
    a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation,
    the_worlds_moves_of_a_way_on_its_rank_one_matrix,
    the_rank_one_matrix_reads_a_number_up_to_a_common_phase,
    numbers_with_one_rank_one_matrix_are_one_object,
    the_turns_factor_two_is_unseen,
    a_makings_two_side_matrices_are_self_adjoint_idempotent_and_add_to_one,
    fun β hadd1 hadd2 hR1 hR2 => a_pairing_that_keeps_the_one_rule_in_each_way_is_the_product β hadd1 hadd2 hR1 hR2⟩

end APFSib.TheK5End
