/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_K2s_states_tell_numbers_apart_only_up_to_a_turn_its_scores_tell_them_apart_exactly_and_a_common_turn_of_both_ends_is_not_seen_the_carrier_and_its_shadow
title: K2's states tell numbers apart only up to a turn, its scores tell them apart exactly, and a common turn of
 both ends is not seen: the carrier and its shadow
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:33 (see the definitions file). P11, record 165 (10 December): "The carrier is
 the raw form of the occupant." Its 21:26 reading (record 227, a statement reading, disclosed): K2's readout algebra
 is read on the raw form, the two-ended scores are readings of the raw form, records are its phase-blind shadow.
 K2's carrier as typed: APFSib.K2Readout.state x = twoEnded x x, at a number x : Fin n → ℂ.
status: theorems on K2's typed readout, for every n.
statement: in words. x, y numbers on n places; u a complex number of size one.
 1. (a_turned_number_has_the_same_state) The state at u x is the state at x.
 2. (states_agree_only_up_to_a_turn) If the states at x and y agree on every matrix, y is x turned by some u of size
    one. So the state is the number up to a turn: a ray.
 3. (scores_from_two_numbers_agree_only_when_the_numbers_are_one) If the two-ended scores from x and from y agree to
    every reference on every matrix, x is y.
 4. (a_common_turn_of_both_ends_is_not_seen) Turning both ends of a two-ended score by the same u leaves it.
 5. (one_turned_end_is_seen) On one place, turning one end by i changes a score.
 6. (one_physical_class_exactly_when_one_profile) B01's physical classes of any profile are equal exactly when the
    profiles are. So under the profile of states the physical states are the rays, and under the profile of scores
    they are the numbers themselves.
note: What it shows: the minimal quotient of K2's numbers under its states is the ray, the phase-blind shadow;
 under its scores to a reference not turned with them it is the raw number. So P11, read as "the carrier is the
 occupant's physical state", holds exactly when the occupant's physical profile holds some reading not blind to a
 turn of the number alone, as a two-ended score to an unturned reference is. Whether a paid reading does so is world
 evidence (Auditor 203); the Seeker's 292, one served receiver computing both relative answers with the forced
 reference 1 + i, is the nearest fact on file. What it does not show: that the count changes. P11 stays counted;
 this pins it to one question about paid readings. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheListedReadingsOfAStateTheSignedRearrangementTheyUndergoAndTheProfilesOfK2sStatesAndScores
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.CarrierShadow

open APFSib.K2Readout Matrix Complex

variable {n : ℕ}

/-- The matrix with `c` at `(i, j)` and nought elsewhere. -/
theorem twoEnded_at_one_entry (x y : Fin n → ℂ) (i j : Fin n) (c : ℂ) :
    twoEnded x y (Matrix.of fun a b => if a = i ∧ b = j then c else 0) = (star (y i) * (c * x j)).re := by
  show (star y ⬝ᵥ ((Matrix.of fun a b => if a = i ∧ b = j then c else 0) *ᵥ x)).re = _
  congr 1
  have hv : ((Matrix.of fun a b => if a = i ∧ b = j then c else 0) *ᵥ x) = fun a => if a = i then c * x j else 0 := by
    funext a
    simp only [mulVec, dotProduct, of_apply]
    by_cases ha : a = i
    · subst ha; simp [Finset.sum_ite_eq']
    · simp [ha]
  rw [hv]
  simp [dotProduct, Finset.sum_ite_eq']

theorem re_and_im_of_entries (x y : Fin n → ℂ) (i j : Fin n) :
    (twoEnded x y (Matrix.of fun a b => if a = i ∧ b = j then (1 : ℂ) else 0) = (star (y i) * x j).re) ∧
      (twoEnded x y (Matrix.of fun a b => if a = i ∧ b = j then I else 0) = -(star (y i) * x j).im) := by
  rw [twoEnded_at_one_entry, twoEnded_at_one_entry]
  constructor
  · simp
  · simp [mul_comm, Complex.mul_re]

theorem star_of_a_turned_number (x : Fin n → ℂ) (u : ℂ) : star (u • x) = star u • star x := by
  funext i
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']

theorem a_unit_times_its_star (u : ℂ) (hu : Complex.normSq u = 1) : star u * u = 1 ∧ u * star u = 1 := by
  have h : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu]; simp
  exact ⟨by rw [mul_comm]; exact h, h⟩

theorem normSq_as_star (z : ℂ) : ((Complex.normSq z : ℝ) : ℂ) = star z * z := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

/-- 1. A turned number has the same state. -/
theorem a_turned_number_has_the_same_state (x : Fin n → ℂ) (u : ℂ) (hu : Complex.normSq u = 1) :
    state (u • x) = state x := by
  ext M
  show (star (u • x) ⬝ᵥ (M *ᵥ (u • x))).re = (star x ⬝ᵥ (M *ᵥ x)).re
  rw [Matrix.mulVec_smul, star_of_a_turned_number, dotProduct_smul, smul_dotProduct, smul_smul]
  simp only [(a_unit_times_its_star u hu).2, one_smul]

/-- 2. States agree only up to a turn. -/
theorem states_agree_only_up_to_a_turn (x y : Fin n → ℂ) (h : state x = state y) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ y = u • x := by
  have key : ∀ i j, star (x i) * x j = star (y i) * y j := by
    intro i j
    have h1 : state x (Matrix.of fun a b => if a = i ∧ b = j then (1 : ℂ) else 0) =
        state y (Matrix.of fun a b => if a = i ∧ b = j then (1 : ℂ) else 0) := by rw [h]
    have h2 : state x (Matrix.of fun a b => if a = i ∧ b = j then I else 0) =
        state y (Matrix.of fun a b => if a = i ∧ b = j then I else 0) := by rw [h]
    simp only [state] at h1 h2
    rw [(re_and_im_of_entries x x i j).1, (re_and_im_of_entries y y i j).1] at h1
    rw [(re_and_im_of_entries x x i j).2, (re_and_im_of_entries y y i j).2] at h2
    exact Complex.ext h1 (by linarith)
  by_cases hx : ∀ k, x k = 0
  · refine ⟨1, by simp, ?_⟩
    funext k
    have hkk := key k k
    rw [hx k, star_zero, zero_mul] at hkk
    have hy : y k = 0 := by
      have e : Complex.normSq (y k) = 0 :=
        Complex.ofReal_injective (by rw [normSq_as_star, ← hkk]; simp)
      exact Complex.normSq_eq_zero.1 e
    simp [hx k, hy]
  · simp only [not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    have hkk := key k k
    have e1 : Complex.normSq (x k) = Complex.normSq (y k) :=
      Complex.ofReal_injective (by rw [normSq_as_star, normSq_as_star, hkk])
    have hyk : y k ≠ 0 := by
      intro e
      rw [e, Complex.normSq_zero] at e1
      exact hk (Complex.normSq_eq_zero.1 e1)
    refine ⟨y k / x k, ?_, ?_⟩
    · rw [Complex.normSq_div, e1, div_self]
      exact (Complex.normSq_pos.2 hyk).ne'
    · funext j
      have hj := key k j
      simp only [Pi.smul_apply, smul_eq_mul]
      have h3 : star (x k) * (x j * y k) = star (x k) * (x k * y j) := by
        linear_combination (y k) * hj - (y j) * hkk
      have h4 : x j * y k = x k * y j := mul_left_cancel₀ (star_ne_zero.2 hk) h3
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      linear_combination (-1 : ℂ) * h4

/-- 3. Scores from two numbers agree to every reference only when the numbers are one. -/
theorem scores_from_two_numbers_agree_only_when_the_numbers_are_one (x x' : Fin n → ℂ)
    (h : ∀ y, twoEnded x y = twoEnded x' y) : x = x' := by
  funext j
  have h1 : twoEnded x (Pi.single j 1) (Matrix.of fun a b => if a = j ∧ b = j then (1 : ℂ) else 0) =
      twoEnded x' (Pi.single j 1) (Matrix.of fun a b => if a = j ∧ b = j then (1 : ℂ) else 0) := by rw [h]
  have h2 : twoEnded x (Pi.single j 1) (Matrix.of fun a b => if a = j ∧ b = j then I else 0) =
      twoEnded x' (Pi.single j 1) (Matrix.of fun a b => if a = j ∧ b = j then I else 0) := by rw [h]
  rw [(re_and_im_of_entries x _ j j).1, (re_and_im_of_entries x' _ j j).1] at h1
  rw [(re_and_im_of_entries x _ j j).2, (re_and_im_of_entries x' _ j j).2] at h2
  simp only [Pi.single_eq_same, star_one, one_mul] at h1 h2
  exact Complex.ext h1 (by linarith)

/-- 4. A common turn of both ends is not seen. -/
theorem a_common_turn_of_both_ends_is_not_seen (x y : Fin n → ℂ) (u : ℂ) (hu : Complex.normSq u = 1) :
    twoEnded (u • x) (u • y) = twoEnded x y := by
  ext M
  show (star (u • y) ⬝ᵥ (M *ᵥ (u • x))).re = (star y ⬝ᵥ (M *ᵥ x)).re
  rw [Matrix.mulVec_smul, star_of_a_turned_number, dotProduct_smul, smul_dotProduct, smul_smul]
  simp only [(a_unit_times_its_star u hu).2, one_smul]

/-- 5. On one place, turning one end by i changes a score. -/
theorem one_turned_end_is_seen :
    twoEnded (I • (fun _ : Fin 1 => (1 : ℂ))) (fun _ => 1) 1 ≠ twoEnded (fun _ : Fin 1 => (1 : ℂ)) (fun _ => 1) 1 := by
  show (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ (I • fun _ => 1))).re ≠
    (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ fun _ => 1)).re
  simp [dotProduct]

/-- 6. B01's physical classes of a profile are equal exactly when the profiles are. -/
theorem one_physical_class_exactly_when_one_profile {Y P : Type} (profile : Y → P → Prop) (a b : Y) :
    APFB01.physicalClass profile a = APFB01.physicalClass profile b ↔ profile a = profile b := by
  constructor
  · intro h
    have e : Equivalence (fun a b : Y => profile a = profile b) :=
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    exact e.eqvGen_iff.1 (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

/-- 6. Under the profile of states, one physical class exactly when one ray. -/
theorem under_the_states_one_physical_class_exactly_when_one_ray (x y : Fin n → ℂ) :
    APFB01.physicalClass stateProfile x = APFB01.physicalClass stateProfile y ↔
      ∃ u : ℂ, Complex.normSq u = 1 ∧ y = u • x := by
  rw [one_physical_class_exactly_when_one_profile]
  constructor
  · intro h
    apply states_agree_only_up_to_a_turn
    ext M
    have := congrFun h (M, state x M)
    simp only [stateProfile, eq_iff_iff, true_iff] at this
    exact this.symm
  · rintro ⟨u, hu, rfl⟩
    funext p
    simp only [stateProfile, a_turned_number_has_the_same_state x u hu]

/-- 6. Under the profile of scores, one physical class exactly when one number. -/
theorem under_the_scores_one_physical_class_exactly_when_one_number (x x' : Fin n → ℂ) :
    APFB01.physicalClass scoreProfile x = APFB01.physicalClass scoreProfile x' ↔ x = x' := by
  rw [one_physical_class_exactly_when_one_profile]
  constructor
  · intro h
    apply scores_from_two_numbers_agree_only_when_the_numbers_are_one
    intro y
    ext M
    have := congrFun h (y, M, twoEnded x y M)
    simp only [scoreProfile, eq_iff_iff, true_iff] at this
    exact this.symm
  · rintro rfl; rfl

end APFSib.CarrierShadow
