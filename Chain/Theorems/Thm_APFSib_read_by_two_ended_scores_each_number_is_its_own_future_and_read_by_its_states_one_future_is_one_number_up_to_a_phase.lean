/-
name: APFSib_read_by_two_ended_scores_each_number_is_its_own_future_and_read_by_its_states_one_future_is_one_number_up_to_a_phase
title: Read by two-ended scores each number is its own future, and read by its states one future is one number up to a phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The two-ended scores with a number at the in-end tell every number apart, so each is its own future.
 2. The states read numbers up to a common phase of size one, and one future is then one number up to such a phase.
 3. The second is strictly coarser: x and ix have one future by states and two by scores.
note: Record 165 (P11) against the minimal predictor, on K2's carrier as typed. It rules nothing. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2sCarrierSteppedByARingMoveAndItsTwoEndedProfile
import Theorems.Thm_APFSib_on_one_raw_block_the_minimal_predictor_of_a_joint_in_one_sense_has_the_products_as_its_states_and_does_not_see_the_hand
import Definitions.Def_APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters

set_option autoImplicit false

namespace APFSib.K2CarrierPredictor

open APFSib.Predictor APFSib.PredictorAt21Dec APFSib.K2Readout APFOccupant.RingWordsSpread

open Matrix Complex

variable {n : ℕ}

theorem star_single (j : Fin n) (a : ℂ) :
    star (Pi.single j a : Fin n → ℂ) = Pi.single j (star a) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

theorem inEnd_at_a_unit (x : Fin n → ℂ) (j : Fin n) (a : ℂ) :
    twoEnded x (Pi.single j a) 1 = (star a * x j).re := by
  show (star (Pi.single j a : Fin n → ℂ) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)).re = _
  rw [one_mulVec, star_single, single_dotProduct]

/-- **The two-ended scores at the in-end tell every number apart.** -/
theorem the_in_end_scores_are_faithful (x x' : Fin n → ℂ) (h : inEnd x = inEnd x') : x = x' := by
  funext j
  have h1 := congrFun h (Pi.single j 1, 1)
  have hI := congrFun h (Pi.single j I, 1)
  simp only [inEnd, inEnd_at_a_unit] at h1 hI
  simp only [star_one, one_mul] at h1
  have e : ∀ z : ℂ, (star I * z).re = z.im := by
    intro z; simp [Complex.mul_re]
  rw [e, e] at hI
  exact Complex.ext h1 hI

/-- **1. Read by its two-ended scores, each carrier state is its own future.** K2's carrier as
typed is exactly the predictor's states of this profile. -/
theorem read_two_ended_each_number_is_its_own_future (x x' : Fin n → ℂ) :
    SameFuture kstep inEnd x x' ↔ x = x' := by
  rw [where_every_step_keeps_the_readings_classes_one_future_is_one_reading kstep inEnd
    (fun m a b h => by rw [the_in_end_scores_are_faithful a b h])]
  exact ⟨the_in_end_scores_are_faithful x x', fun h => h ▸ rfl⟩

theorem state_at_a_single (x : Fin n → ℂ) (k j : Fin n) (c : ℂ) :
    state x (single k j c) = (star (x k) * (c * x j)).re := by
  show (star x ⬝ᵥ (single k j c *ᵥ x)).re = _
  rw [single_mulVec_eq, dotProduct_smul, dotProduct_single, smul_eq_mul, Pi.star_apply, mul_one,
    mul_comm]

theorem state_of_a_phase (x : Fin n → ℂ) (c : ℂ) (hc : normSq c = 1) : state (c • x) = state x := by
  ext M
  show (star (c • x) ⬝ᵥ (M *ᵥ (c • x))).re = (star x ⬝ᵥ (M *ᵥ x)).re
  have hs : star (c • x) = star c • star x := by
    funext k; simp [Pi.smul_apply]
  have this : star c * c = 1 := by
    rw [show star c = (starRingEnd ℂ) c from rfl, mul_comm, mul_conj, hc]; simp
  rw [hs, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    this, one_mul]

/-- **The states read the numbers up to a common phase of size one.** -/
theorem one_state_is_one_number_up_to_a_phase (x x' : Fin n → ℂ) :
    state x = state x' ↔ ∃ c : ℂ, normSq c = 1 ∧ x' = c • x := by
  constructor
  · intro h
    -- The table of products star (x k) * x j is read off the state.
    have hG : ∀ k j, star (x k) * x j = star (x' k) * x' j := by
      intro k j
      have h1 := congrArg (fun f => f (single k j 1)) h
      have hI := congrArg (fun f => f (single k j I)) h
      simp only [state_at_a_single, one_mul] at h1 hI
      have e : ∀ z : ℂ, (star (x k) * (I * x j)).re = -(star (x k) * x j).im := by
        intro z; rw [show star (x k) * (I * x j) = I * (star (x k) * x j) by ring, I_mul_re]
      have e' : (star (x' k) * (I * x' j)).re = -(star (x' k) * x' j).im := by
        rw [show star (x' k) * (I * x' j) = I * (star (x' k) * x' j) by ring, I_mul_re]
      rw [e 0, e'] at hI
      exact Complex.ext h1 (neg_inj.1 hI)
    by_cases hx : x = 0
    · refine ⟨1, by simp, ?_⟩
      subst hx
      funext k
      have := hG k k
      simp only [Pi.zero_apply, star_zero, mul_zero] at this
      have h0 : (normSq (x' k) : ℂ) = 0 := by
        rw [normSq_eq_conj_mul_self]; exact this.symm
      simpa using (map_eq_zero normSq).1 (by exact_mod_cast h0)
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra hall
        simp only [ne_eq, not_exists, not_not] at hall
        exact hx (funext hall)
      have hnj : normSq (x' j) = normSq (x j) := by
        have := hG j j
        have e1 : ((normSq (x j) : ℝ) : ℂ) = star (x j) * x j := normSq_eq_conj_mul_self
        have e2 : ((normSq (x' j) : ℝ) : ℂ) = star (x' j) * x' j := normSq_eq_conj_mul_self
        exact_mod_cast (e2.trans (this.symm.trans e1.symm))
      refine ⟨x' j / x j, ?_, ?_⟩
      · rw [map_div₀, hnj, div_self]
        exact (normSq_pos.2 hj).ne'
      · funext k
        have hkj := congrArg (starRingEnd ℂ) (hG k j)
        simp only [map_mul, show ∀ z : ℂ, (starRingEnd ℂ) (star z) = z from fun z => star_star z] at hkj
        -- hkj : x k * conj (x j) = x' k * conj (x' j)
        have hn : (starRingEnd ℂ) (x' j) * x' j = (starRingEnd ℂ) (x j) * x j := by
          rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, hnj]
        have hxj : (starRingEnd ℂ) (x j) * x j ≠ 0 := by
          rw [← normSq_eq_conj_mul_self]; exact_mod_cast (normSq_pos.2 hj).ne'
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        have : x' k * ((starRingEnd ℂ) (x j) * x j) = x' j * x k * (starRingEnd ℂ) (x j) := by
          calc x' k * ((starRingEnd ℂ) (x j) * x j)
              = x' k * ((starRingEnd ℂ) (x' j) * x' j) := by rw [hn]
            _ = (x' k * (starRingEnd ℂ) (x' j)) * x' j := by ring
            _ = (x k * (starRingEnd ℂ) (x j)) * x' j := by rw [← hkj]
            _ = x' j * x k * (starRingEnd ℂ) (x j) := by ring
        have h2 := mul_left_cancel₀ hxj (show (starRingEnd ℂ) (x j) * x j * x' k =
            (starRingEnd ℂ) (x j) * x j * (x' j * x k / x j) by
          rw [mul_comm ((starRingEnd ℂ) (x j) * x j) (x' k), this]; field_simp)
        rw [h2]; field_simp
  · rintro ⟨c, hc, rfl⟩
    exact (state_of_a_phase x c hc).symm

/-- **2. Read by its states, one future is one number up to a common phase of size one.** -/
theorem read_by_states_one_future_is_one_number_up_to_a_phase (x x' : Fin n → ℂ) :
    SameFuture kstep state x x' ↔ ∃ c : ℂ, normSq c = 1 ∧ x' = c • x := by
  rw [where_every_step_keeps_the_readings_classes_one_future_is_one_reading kstep state ?_]
  · exact one_state_is_one_number_up_to_a_phase x x'
  · intro m a b h
    obtain ⟨c, hc, rfl⟩ := (one_state_is_one_number_up_to_a_phase a b).1 h
    show state (rmat m *ᵥ a) = state (rmat m *ᵥ (c • a))
    rw [mulVec_smul, state_of_a_phase _ c hc]

/-- **The shadow is strict.** On one ring or more, `x` and `i x` have one future when read by
their states, and two when read by their two-ended scores. -/
theorem the_states_shadow_is_strict (hn : 0 < n) :
    ∃ x x' : Fin n → ℂ, SameFuture kstep state x x' ∧ ¬ SameFuture kstep inEnd x x' := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨Pi.single j 1, I • Pi.single j 1, ?_, ?_⟩
  · exact (read_by_states_one_future_is_one_number_up_to_a_phase _ _).2 ⟨I, by simp, rfl⟩
  · rw [read_two_ended_each_number_is_its_own_future]
    intro h
    have := congrArg Complex.re (congrFun h j)
    simp [j] at this

end APFSib.K2CarrierPredictor
