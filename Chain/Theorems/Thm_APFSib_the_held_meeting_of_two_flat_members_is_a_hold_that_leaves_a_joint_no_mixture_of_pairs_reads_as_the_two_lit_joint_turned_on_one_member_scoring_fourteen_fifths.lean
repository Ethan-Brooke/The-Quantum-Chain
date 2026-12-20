/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_held_meeting_of_two_flat_members_is_a_hold_that_leaves_a_joint_no_mixture_of_pairs_reads_as_the_two_lit_joint_turned_on_one_member_scoring_fourteen_fifths
title: The held meeting of two flat members, a hold, leaves a joint that no mixture of pairs reads as: the two-lit joint turned on one member, scoring fourteen fifths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (10:28 and 11:15). The ruling of 30 November 16:54 (the meeting held is the parity quarter
 turn, a hold that keeps no record; `qturn2` and `qturn2_is_hold` on file). The sums-of-pairs packet (Closet 50240d3).
status: theorems on supplied definitions, on `qturn2` and on the sums-of-pairs packet.
statement:
 1. A flat member reads the unit as one.
 2. The held meeting takes the pair of two flat members to the met joint.
 3. The met joint is no pair.
 4. Vm is a turn: Vm* Vm = 1 and Vm Vm* = 1. The met joint is the two-lit joint with the second member turned by Vm.
 5. Turning a joint by K moves a reading of M to a reading of K* M K; turning the second member moves its setting.
    A turned unit member is a unit member.
 6. The met joint scores 14/5 on Z, X and the turned settings C0, C1.
 7. Every mixture of pairs of unit members scores at most two on those settings.
 8. So the held meeting of two flat members leaves a joint that no mixture of pairs reads as.
note: The held meeting is a hold (ruled 30 November; `qturn2_is_hold` on file): it keeps no record and bills
 nothing. So in the world as ruled, a meeting that keeps no record joins two members that are a pair into a joint
 that is no pair and no mixture of pairs: entanglement by a hold, not by a reading. C0 and C1 have entries in whole
 numbers, i and fifths: C0 = (4X + 3Y)/5 and C1 = (3Y - 4X)/5. What is NOT shown: that any receiver or occupant
 prepares two flat members at one place with one heading, executes the four settings, or keeps the members at two
 places afterwards; that a weight is a probability; that a member's setting acts on the joint as Kronecker with the
 unit (the far end's item (v)). The joint as pairs and sums of pairs is this seat's reading of P10 ring by ring,
 flagged in the sums-of-pairs packet. No count change is claimed. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoFlatMembersTheirHeldMeetingTheSecondMembersTurnAndTheTurnedSettings
import Theorems.Thm_APFSib_joined_by_pairs_and_sums_of_pairs_two_members_of_two_rings_have_a_joint_that_is_no_mixture_of_pairs_it_scores_fourteen_fifths_where_every_mixture_of_pairs_scores_at_most_two

set_option autoImplicit false

namespace APFSib.HeldMeeting

open Matrix Complex APFSib.SumsOfPairs APFSib.HoldWorld
open scoped Kronecker

/-- 1. A flat member reads the unit as one. -/
theorem a_flat_member_reads_the_unit_as_one : APFSib.K2Readout.state flat 1 = 1 := by
  rw [a_member_reads_the_unit_as_its_sum_of_squares]
  simp [flat, c]; norm_num

/-- 2. The held meeting takes the pair of two flat members to the met joint. -/
theorem the_held_meeting_takes_two_flat_members_to_the_met_joint : qturn2 *ᵥ pair flat flat = met := by
  funext p
  simp [qturn2, met, pair, flat, mulVec_diagonal]
  ring_nf

/-- 3. The met joint is no pair. -/
theorem the_met_joint_is_no_pair : ¬ ∃ x y : Fin 2 → ℂ, pair x y = met := by
  rintro ⟨x, y, h⟩
  have h00 : x 0 * y 0 = c * c := by simpa [pair, met] using congrFun h (0,0)
  have h11 : x 1 * y 1 = c * c := by simpa [pair, met] using congrFun h (1,1)
  have h01 : x 0 * y 1 = c * c * I := by simpa [pair, met] using congrFun h (0,1)
  have h10 : x 1 * y 0 = c * c * I := by simpa [pair, met] using congrFun h (1,0)
  have e : (x 0 * y 0) * (x 1 * y 1) = (x 0 * y 1) * (x 1 * y 0) := by ring
  rw [h00, h11, h01, h10] at e
  have e2 : c * c * (c * c) * 2 = 0 := by linear_combination e + c * c * (c * c) * Complex.I_sq
  have hc : c * c * (c * c) * 2 ≠ 0 := by
    have : c * c * (c * c) * 2 = -(1 / 2 : ℂ) := by
      apply Complex.ext <;> (simp [c, Complex.mul_re, Complex.mul_im]; try norm_num)
    rw [this]; norm_num
  exact hc e2

/-- 4. Vm is a turn. -/
theorem Vm_is_a_turn : Vmᴴ * Vm = 1 ∧ Vm * Vmᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Vm, c, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_ofNat, Complex.div_ofNat_re,
      Complex.div_ofNat_im] <;> norm_num

/-- 4. The met joint is the two-lit joint with the second member turned by Vm. -/
theorem the_met_joint_is_the_two_lit_joint_with_the_second_member_turned :
    met = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Vm) *ᵥ bell := by
  funext p; rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [met, bell, Vm, mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply] <;> ring_nf

/-- 5. Turning a joint by K moves a reading of M to a reading of K* M K. -/
theorem turning_a_joint_moves_the_reading (K M : Matrix J J ℂ) (v : J → ℂ) :
    jread (K *ᵥ v) M = jread v (Kᴴ * M * K) := by
  simp only [jread]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- 5. Turning a member moves a reading of B to a reading of R* B R. -/
theorem turning_a_member_moves_the_reading (R B : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    lread (R *ᵥ y) B = lread y (Rᴴ * B * R) := by
  simp only [lread]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- 5. Turning the second member of a joint moves its setting. -/
theorem turning_the_second_member_moves_its_setting (R A B : Matrix (Fin 2) (Fin 2) ℂ) (v : J → ℂ) :
    jread (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ R) *ᵥ v) (A ⊗ₖ B) = jread v (A ⊗ₖ (Rᴴ * B * R)) := by
  rw [turning_a_joint_moves_the_reading, Matrix.conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- 5. A turned unit member is a unit member. -/
theorem a_turned_unit_member_is_a_unit_member (R : Matrix (Fin 2) (Fin 2) ℂ) (hR : Rᴴ * R = 1)
    (y : Fin 2 → ℂ) : APFSib.K2Readout.state (R *ᵥ y) 1 = APFSib.K2Readout.state y 1 := by
  have h := turning_a_member_moves_the_reading R 1 y
  rw [Matrix.mul_one, hR] at h
  have e : ∀ x : Fin 2 → ℂ, APFSib.K2Readout.state x 1 = (lread x 1).re := fun x => rfl
  rw [e, e, h]

theorem the_turned_settings_turn_back : Vmᴴ * C0 * Vm = B0 ∧ Vmᴴ * C1 * Vm = B1 := by
  obtain ⟨h1, h2⟩ := Vm_is_a_turn
  constructor
  · simp only [C0, ← Matrix.mul_assoc, h1, Matrix.one_mul]; rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  · simp only [C1, ← Matrix.mul_assoc, h1, Matrix.one_mul]; rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- 6. The turned settings have entries in whole numbers, i and fifths. -/
theorem the_turned_settings_in_coordinates :
    C0 = !![0, (4 - 3 * I) / 5; (4 + 3 * I) / 5, 0] ∧ C1 = !![0, (-4 - 3 * I) / 5; (-4 + 3 * I) / 5, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [C0, C1, Vm, B0, B1, c, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im] <;> norm_num

/-- 6. The met joint scores fourteen fifths on the turned settings. -/
theorem the_met_joint_scores_fourteen_fifths : chshMet met = 14 / 5 := by
  obtain ⟨h0, h1⟩ := the_turned_settings_turn_back
  rw [chshMet, the_met_joint_is_the_two_lit_joint_with_the_second_member_turned]
  simp only [turning_the_second_member_moves_its_setting, h0, h1]
  exact the_two_lit_joint_scores_fourteen_fifths

/-- 7. Every mixture of pairs of unit members scores at most two on the turned settings. -/
theorem every_mixture_of_pairs_scores_at_most_two_on_the_turned_settings {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixChshMet w xs ys ≤ 2 := by
  obtain ⟨h1, h2⟩ := Vm_is_a_turn
  have hVh : Vmᴴᴴ * Vmᴴ = 1 := by rw [conjTranspose_conjTranspose, h2]
  have move : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ),
      jread (pair x y) (A ⊗ₖ (Vm * B * Vmᴴ)) = jread (pair x (Vmᴴ *ᵥ y)) (A ⊗ₖ B) := by
    intro A B x y
    rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      turning_a_member_moves_the_reading, conjTranspose_conjTranspose]
  have e : mixChshMet w xs ys = mixChsh w xs (fun i => Vmᴴ *ᵥ ys i) := by
    simp only [mixChshMet, mixChsh, mixRead, C0, C1, move]
  rw [e]
  refine every_mixture_of_pairs_scores_at_most_two w xs _ hw hs hx fun i => ?_
  rw [a_turned_unit_member_is_a_unit_member _ hVh, hy i]

/-- 8. So the held meeting of two flat members leaves a joint that no mixture of pairs reads as. -/
theorem so_the_held_meeting_of_two_flat_members_leaves_a_joint_no_mixture_of_pairs_reads_as {k : ℕ}
    (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixChshMet w xs ys < chshMet (qturn2 *ᵥ pair flat flat) := by
  rw [the_held_meeting_takes_two_flat_members_to_the_met_joint, the_met_joint_scores_fourteen_fifths]
  have := every_mixture_of_pairs_scores_at_most_two_on_the_turned_settings w xs ys hw hs hx hy
  linarith

end APFSib.HeldMeeting
