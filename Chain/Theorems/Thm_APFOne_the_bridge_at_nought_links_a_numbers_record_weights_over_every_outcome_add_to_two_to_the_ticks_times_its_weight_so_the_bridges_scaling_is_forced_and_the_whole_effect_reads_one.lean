/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_bridge_at_nought_links_a_numbers_record_weights_over_every_outcome_add_to_two_to_the_ticks_times_its_weight_so_the_bridges_scaling_is_forced_and_the_whole_effect_reads_one
title: The bridge at nought links, its scaling from the weight law. A number held at one place leaves, over every
 outcome of a measurement, record weights that add to two to the power of the measurement's ticks times its own weight.
 So the bridge's scaling, by a half for each tick and by the number's own weight, is the one scaling under which every
 whole effect reads one on every number, and the whole effect reads one on every mixture
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:56 Pacific: "Let's do 1-3". A direction; not a ruling.
 Step 3 of this seat's plan: the bridge's scaling from the weight law. The weight law is row 484, statement 12 (Sib's
 grid motion, MSG 232): summed over the places, the weight doubles in each tick. The bridge of record names its scaling
 a choice (its definition 13). The definitions file of row 486.
status: PROVED, of the definitions on file. That a whole effect should read one on every number is the far end's
 demand (Paper 5's normalization of a measurement), not an input and not a call; statement 7 says the scaling is
 forced given it. The mixtures (Mix) and the effects as sets of outcomes (Eff) stay the bridge's choices.
statement: in words.
 1. A knock keeps a number's weight.
 2. A number's weight is the weight of its part on one side plus the weight of its part on the other.
 3. A field nought off a finite set of places is, after a list of steps, nought off the places the list can reach.
 4. The weight law for lists. Summed over the places the list can reach, the weight after the list is two to the
    power of its ticks times the weight summed over the set it started from.
 5. A number held at one place leaves, summed over every outcome of a measurement, record weights adding to two to the
    power of the measurement's ticks times its own weight.
 6. Scaled by a half for each tick and by its own weight, a number of weight not nought reads one on the whole effect.
 7. Forced: a scaling that makes the whole effect read one on a number of weight not nought is one over two to the
    ticks times the number's weight.
 8. Without the half for each tick, the whole effect of a measurement with t ticks reads two to the t on every number
    of weight not nought.
 9. The whole effect reads one on every mixture.
note: Beside the chain. It turns one of the bridge's three choices into a theorem of the weight law and the far end's
 normalization. No lane. Nothing here says a weight is a probability. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices
import Theorems.Thm_APFOne_Sibs_grid_motion_at_nought_links_a_speed_limit_of_one_step_a_tick_the_back_tick_undoes_the_axes_alike_waves_and_their_dispersion_the_weights_flow_and_its_centres_velocity

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.BridgeAtNought

/-- 1. A knock keeps a number's weight. -/
theorem a_knock_keeps_a_numbers_weight (q : Num4) : weight (iTurn q) = weight q := by
  simp only [iTurn, turnInPlace, qmul, weight]
  ring

/-- 2. A number's weight is the weight of its part on one side plus the weight of its part on the other. -/
theorem a_numbers_weight_is_the_weight_of_its_two_parts (q : Num4) :
    weight (APFPaper6.MarkWorld.partOn true q) + weight (APFPaper6.MarkWorld.partOn false q) = weight q := by
  simp only [APFPaper6.MarkWorld.partOn, weight]
  ring

theorem iTurn_zero : iTurn ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

theorem wt_eq_weight (q : Num4) : APFOne.GridMotion.wt q = weight q := by
  simp only [APFOne.GridMotion.wt, weight]
  ring

theorem tick_nought_off (k : Fin 3) (S : Finset V3) (ψ : V3 → Num4) (hS : ∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩)
    (p : V3) (hp : p ∉ S.image (ahead k) ∪ S.image (behind k)) : tickField k ψ p = ⟨0, 0, 0, 0⟩ := by
  have hb : behind k p ∉ S := by
    intro h; apply hp
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, h, APFOne.GridMotion.ahead_behind k p⟩)
  have ha : ahead k p ∉ S := by
    intro h; apply hp
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, APFOne.GridMotion.behind_ahead k p⟩)
  simp only [tickField, hS _ hb, hS _ ha, APFOne.GridMotion.relay_zero]

/-- 3. A field nought off a finite set is, after a list of steps, nought off the places the list can reach. -/
theorem after_a_list_a_field_is_nought_off_the_places_it_can_reach (l : List Step) :
    ∀ (S : Finset V3) (ψ : V3 → Num4), (∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩) →
      ∀ p, p ∉ reach S l → run l ψ p = ⟨0, 0, 0, 0⟩ := by
  induction l with
  | nil => intro S ψ hS p hp; exact hS p hp
  | cons st l ih =>
    intro S ψ hS p hp
    cases st with
    | tick k => exact ih _ _ (tick_nought_off k S ψ hS) p hp
    | knock =>
      exact ih S _ (fun p' hp' => by simp only [hS p' hp', iTurn_zero]) p hp
    | knockAt q =>
      refine ih S _ (fun p' hp' => ?_) p hp
      unfold knockAt
      split_ifs <;> simp only [hS p' hp', iTurn_zero]

/-- 4. The weight law for lists: summed over the places the list can reach, the weight after it is two to the power
of its ticks times the weight summed over where it started. -/
theorem the_weight_law_for_lists (l : List Step) :
    ∀ (S : Finset V3) (ψ : V3 → Num4), (∀ p, p ∉ S → ψ p = ⟨0, 0, 0, 0⟩) →
      ∑ p ∈ reach S l, weight (run l ψ p) = 2 ^ ticks l * ∑ p ∈ S, weight (ψ p) := by
  induction l with
  | nil => intro S ψ _; simp [reach, run, ticks]
  | cons st l ih =>
    intro S ψ hS
    cases st with
    | tick k =>
      simp only [reach, run, ticks]
      rw [ih _ _ (tick_nought_off k S ψ hS), pow_succ, mul_assoc]
      congr 1
      have h := APFOne.GridMotion.summed_over_the_places_the_weight_doubles_in_each_tick k S ψ hS
      simp only [wt_eq_weight, APFOne.GridMotion.oneStep] at h
      rw [h]
    | knock =>
      simp only [reach, run, ticks]
      rw [ih S _ (fun p' hp' => by simp only [hS p' hp', iTurn_zero])]
      simp only [a_knock_keeps_a_numbers_weight]
    | knockAt q =>
      simp only [reach, run, ticks]
      rw [ih S _ (fun p' hp' => by unfold knockAt; split_ifs <;> simp only [hS p' hp', iTurn_zero])]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold knockAt
      split_ifs
      · exact a_knock_keeps_a_numbers_weight _
      · rfl

theorem onlyAt_nought_off (p : V3) (v : Num4) : ∀ p', p' ∉ ({p} : Finset V3) → onlyAt p v p' = ⟨0, 0, 0, 0⟩ := by
  intro p' hp'
  simp only [Finset.mem_singleton] at hp'
  simp only [onlyAt, if_neg hp']

/-- 5. A number held at one place leaves, summed over every outcome of a measurement, record weights adding to two
to the power of the measurement's ticks times its own weight. -/
theorem over_every_outcome_a_numbers_record_weights_add_to_two_to_the_ticks_times_its_weight
    (p : V3) (m : Meas) (v : Num4) :
    ∑ o : Out p m, reading m p o.1.1 o.2 v = 2 ^ ticks m * weight v := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, reading]
  have e : ∀ q : {q : V3 // q ∈ reach {p} m},
      weight (APFPaper6.MarkWorld.partOn true (run m (onlyAt p v) q.1)) +
        weight (APFPaper6.MarkWorld.partOn false (run m (onlyAt p v) q.1)) = weight (run m (onlyAt p v) q.1) :=
    fun q => a_numbers_weight_is_the_weight_of_its_two_parts _
  simp only [e]
  rw [Finset.sum_coe_sort (reach {p} m) (fun q => weight (run m (onlyAt p v) q)),
    the_weight_law_for_lists m {p} (onlyAt p v) (onlyAt_nought_off p v)]
  simp [onlyAt]

/-- 6. Scaled by a half for each tick and by its own weight, a number of weight not nought reads one on the whole
effect. -/
theorem scaled_by_a_half_a_tick_and_its_own_weight_a_number_reads_one_on_the_whole_effect
    (p : V3) (m : Meas) (v : Num4) (hv : weight v ≠ 0) :
    (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) / ((2 : ℝ) ^ ticks m * (weight v : ℝ)) = 1 := by
  have h := over_every_outcome_a_numbers_record_weights_add_to_two_to_the_ticks_times_its_weight p m v
  have h' : (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) = (2 : ℝ) ^ ticks m * (weight v : ℝ) := by
    exact_mod_cast h
  rw [h']
  have : (2 : ℝ) ^ ticks m * (weight v : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast hv)
  exact div_self this

/-- 7. Forced: a scaling under which the whole effect reads one on a number of weight not nought is one over two to
the ticks times the number's weight. -/
theorem the_scaling_that_makes_the_whole_effect_read_one_is_a_half_a_tick_and_one_over_the_weight
    (p : V3) (m : Meas) (v : Num4) (hv : weight v ≠ 0) (f : ℝ)
    (hf : (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) * f = 1) :
    f = 1 / ((2 : ℝ) ^ ticks m * (weight v : ℝ)) := by
  have h := over_every_outcome_a_numbers_record_weights_add_to_two_to_the_ticks_times_its_weight p m v
  have h' : (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) = (2 : ℝ) ^ ticks m * (weight v : ℝ) := by
    exact_mod_cast h
  rw [h'] at hf
  have : (2 : ℝ) ^ ticks m * (weight v : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast hv)
  field_simp
  linarith

/-- 8. Without the half for each tick, the whole effect of a measurement reads two to its ticks on every number of
weight not nought. -/
theorem without_the_half_a_tick_the_whole_effect_reads_two_to_the_ticks
    (p : V3) (m : Meas) (v : Num4) (hv : weight v ≠ 0) :
    (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) / (weight v : ℝ) = (2 : ℝ) ^ ticks m := by
  have h := over_every_outcome_a_numbers_record_weights_add_to_two_to_the_ticks_times_its_weight p m v
  have h' : (∑ o : Out p m, (reading m p o.1.1 o.2 v : ℝ)) = (2 : ℝ) ^ ticks m * (weight v : ℝ) := by
    exact_mod_cast h
  rw [h']
  have hw : (weight v : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp

/-- 9. The whole effect reads one on every mixture. -/
theorem the_whole_effect_reads_one_on_every_mixture (p : V3) (m : Meas) (st : Mix) :
    worldWeight p st ⟨m, Finset.univ⟩ = 1 := by
  unfold worldWeight
  have e : ∀ i, (((st.2.1 i).1 : ℝ) * ((∑ o ∈ (Finset.univ : Finset (Out p m)),
      (reading m p o.1.1 o.2 (st.2.1 i).2 : ℝ)) / ((2 : ℝ) ^ ticks m * (weight (st.2.1 i).2 : ℝ)))) =
      ((st.2.1 i).1 : ℝ) := by
    intro i
    rw [scaled_by_a_half_a_tick_and_its_own_weight_a_number_reads_one_on_the_whole_effect p m _
      ((st.2.2.1 i).2), mul_one]
  simp only [e]
  have h := st.2.2.2
  have hm := map_sum (Rat.castHom ℝ) (fun i => (st.2.1 i).1) Finset.univ
  simp only [Rat.coe_castHom] at hm
  rw [← hm, h]
  simp

end APFOne.BridgeAtNought
