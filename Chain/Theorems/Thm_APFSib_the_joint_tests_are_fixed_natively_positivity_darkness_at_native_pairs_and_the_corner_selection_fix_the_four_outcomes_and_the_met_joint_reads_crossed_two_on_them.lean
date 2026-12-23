/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_joint_tests_are_fixed_natively_positivity_darkness_at_native_pairs_and_the_corner_selection_fix_the_four_outcomes_and_the_met_joint_reads_crossed_two_on_them
title: The joint tests are fixed natively: positivity, darkness at native pairs and the corner selection fix the four outcomes, and the met joint reads crossed two on them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:53): "Yes, inform the team then derive your missing part". Auditor 230 by Builder
 549. Seeker 312, Seeker 315. This seat's locality packet (Closet 7a8b0ae) and native-tests packet (Closet 4e50153).
status: theorems on supplied definitions and on the packets named.
statement:
 1. A positive joint test that reads nought on a joint sends it to nought. If two positive tests sum to one that
    sends a joint to nought, each sends it to nought.
 2. Flat less knocked is ring 1 alone, and knocked less i flat is ring 0 alone. So a test that sends the pairs of a
    member with flat and with knocked to nought sends the pairs with either ring alone to nought.
 3. The blocked reference of a phase outcome is c times the other outcome's direction.
 4. Four outcomes that send every other direction of an orthogonal set to nought, and sum to the unit, act on the
    set as the four product effects; on a spanning set that fixes them.
 5. Four joint outcomes (the first member's phase outcome, the second member's ring) that are positive, sum over
    the phase outcome to the corner selection of the ring, and read nought on the pairs of the first member's
    blocked reference with flat and with knocked, are the products of the phase effects with the coordinate
    selections. The same with the members' roles exchanged.
 6. The products meet the premises, so they are not empty; the four zero tests do not.
 7. So on any such four outcomes, and any such four with the roles exchanged, the signed sums are Y with Z and Z with
    Y, the met joint reads crossed two, and every mixture of pairs reads at most one.
note: This answers Auditor 230's point without a preparation of unequal radii. Every preparation used is native and
 has equal radii: flat, flat knocked once on ring 1 (c, ic), and three times (c, -ic). What fixes the joint tests is
 not a reading of their values on pairs but three structural premises: positivity (a test's effect is positive on
 the four rings), darkness (a joint outcome cannot pass where the first member's phase outcome is blocked, read at
 native pairs, which span because flat and knocked span the second member's numbers), and coarse-graining
 (forgetting the first member's phase outcome leaves the second member's coordinate selection, which on the joint
 is the corner selection). Darkness and positivity are support statements, in the manner of Seeker 315. The
 coarse-graining premise is the one structural premise about the joint test; it is supplied, not derived, and it
 is the place the Auditor's "another physical constraint on the joint test" is met. Each premise speaks of pairs of
 native members, so it presupposes two members prepared together at one place, the open item of the native
 meeting; nothing here executes that. No count change is claimed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_PhaseAndCoordinateOutcomesOnTheJointTheBlockedReferencesAndTheSupportPremisesThatFixTheJointTests
import Theorems.Thm_APFSib_with_the_coordinate_and_phase_tests_alone_the_met_joint_reads_crossed_two_and_the_two_lit_joint_straight_two_where_every_mixture_of_pairs_reads_at_most_one

set_option autoImplicit false

namespace APFSib.NativeJointTests

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.NativeTests APFSib.Locality
open scoped Kronecker ComplexOrder

/-- 1. A positive joint test that reads nought on a joint sends it to nought. -/
theorem a_positive_test_dark_at_a_joint_sends_it_to_nought {E : Matrix J J ℂ} (hE : E.PosSemidef)
    {v : J → ℂ} (h : jread v E = 0) : E *ᵥ v = 0 := by
  have hpos := (posSemidef_iff_dotProduct_mulVec.mp hE).2
  have herm : Eᴴ = E := hE.1
  set w := E *ᵥ v with hw
  have hvw : star v ⬝ᵥ (E *ᵥ w) = star w ⬝ᵥ w := by
    have : star v ᵥ* E = star w := by rw [hw, Matrix.star_mulVec, herm]
    rw [dotProduct_mulVec, this]
  have h0 : star v ⬝ᵥ (E *ᵥ v) = 0 := h
  have hn := dotProduct_star_self_nonneg w
  have hm := hpos w
  rw [Complex.nonneg_iff] at hn hm
  have key : ∀ s : ℝ, 0 ≤ -2 * s * (star w ⬝ᵥ w).re + s ^ 2 * (star w ⬝ᵥ (E *ᵥ w)).re := by
    intro s
    have q := hpos (v - (s : ℂ) • w)
    rw [Complex.nonneg_iff] at q
    have e : star (v - (s : ℂ) • w) ⬝ᵥ (E *ᵥ (v - (s : ℂ) • w))
        = star v ⬝ᵥ (E *ᵥ v) - (s : ℂ) * star v ⬝ᵥ (E *ᵥ w) - (s : ℂ) * star w ⬝ᵥ (E *ᵥ v)
          + (s : ℂ) * (s : ℂ) * star w ⬝ᵥ (E *ᵥ w) := by
      simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_sub, mulVec_smul,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [e, h0, hvw, ← hw] at q
    have q1 := q.1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at q1
    have hs : ((s : ℂ) * (s : ℂ)).im = 0 := by simp
    rw [hs, zero_mul, sub_zero] at q1
    nlinarith [q1]
  set N := (star w ⬝ᵥ w).re
  set M := (star w ⬝ᵥ (E *ᵥ w)).re
  have hN : N = 0 := by
    have k := key (N / (M + 1))
    have hM1 : 0 < M + 1 := by linarith [hm.1]
    have e2 : -2 * (N / (M + 1)) * N + (N / (M + 1)) ^ 2 * M = N ^ 2 * (-M - 2) / (M + 1) ^ 2 := by
      field_simp; ring
    rw [e2] at k
    have : N ^ 2 * (-M - 2) ≥ 0 := by
      have := div_nonneg_iff.mp k
      rcases this with ⟨a, _⟩ | ⟨_, b⟩
      · exact a
      · nlinarith [sq_nonneg (M + 1), b]
    nlinarith [sq_nonneg N, hm.1]
  have hz : star w ⬝ᵥ w = 0 :=
    Complex.ext (by rw [Complex.zero_re]; exact hN) (by rw [Complex.zero_im]; exact hn.2.symm)
  exact dotProduct_star_self_eq_zero.mp hz

/-- 1. If two positive tests sum to one that sends a joint to nought, each sends it to nought. -/
theorem two_positive_tests_whose_sum_sends_a_joint_to_nought_each_send_it_to_nought {E1 E2 : Matrix J J ℂ}
    (h1 : E1.PosSemidef) (h2 : E2.PosSemidef) {v : J → ℂ} (h : (E1 + E2) *ᵥ v = 0) :
    E1 *ᵥ v = 0 ∧ E2 *ᵥ v = 0 := by
  have hs : star v ⬝ᵥ (E1 *ᵥ v) + star v ⬝ᵥ (E2 *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, h, dotProduct_zero]
  have n1 := h1.dotProduct_mulVec_nonneg v
  have n2 := h2.dotProduct_mulVec_nonneg v
  rw [Complex.nonneg_iff] at n1 n2
  have hre := congrArg Complex.re hs
  rw [Complex.add_re, Complex.zero_re] at hre
  have z1 : star v ⬝ᵥ (E1 *ᵥ v) = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re]; linarith [n1.1, n2.1]
    · rw [Complex.zero_im]; exact n1.2.symm
  have z2 : star v ⬝ᵥ (E2 *ᵥ v) = 0 := by rw [z1, zero_add] at hs; exact hs
  exact ⟨a_positive_test_dark_at_a_joint_sends_it_to_nought h1 z1, a_positive_test_dark_at_a_joint_sends_it_to_nought h2 z2⟩

theorem pair_sub_left (x y z : Fin 2 → ℂ) : pair (x - y) z = pair x z - pair y z := by
  funext p; simp only [pair, Pi.sub_apply]; ring

theorem pair_sub_right (x y z : Fin 2 → ℂ) : pair x (y - z) = pair x y - pair x z := by
  funext p; simp only [pair, Pi.sub_apply]; ring

theorem pair_add_left (x y z : Fin 2 → ℂ) : pair (x + y) z = pair x z + pair y z := by
  funext p; simp only [pair, Pi.add_apply]; ring

theorem pair_add_right (x y z : Fin 2 → ℂ) : pair x (y + z) = pair x y + pair x z := by
  funext p; simp only [pair, Pi.add_apply]; ring

theorem pair_smul_left (k : ℂ) (x y : Fin 2 → ℂ) : pair (k • x) y = k • pair x y := by
  funext p; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring

theorem pair_smul_right (k : ℂ) (x y : Fin 2 → ℂ) : pair x (k • y) = k • pair x y := by
  funext p; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring

/-- 2. Flat less knocked is ring 1 alone. -/
theorem flat_less_knocked_is_ring_one_alone : flat - knocked = (Pi.single 1 1 : Fin 2 → ℂ) := by
  funext j; fin_cases j
  · simp [flat, knocked]
  · simp only [Pi.sub_apply, flat, knocked, c]
    simp
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- 2. Knocked less i flat is ring 0 alone. -/
theorem knocked_less_i_flat_is_ring_zero_alone : knocked - I • flat = (Pi.single 0 1 : Fin 2 → ℂ) := by
  funext j; fin_cases j
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, flat, knocked, c]
    simp
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · simp [flat, knocked]

theorem c_is_not_nought : c ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [c] at this

/-- 2. A test sending the pairs of a member with flat and with knocked to nought sends those with either ring
alone to nought. -/
theorem second_flat_and_knocked_give_either_ring (M : Matrix J J ℂ) (x : Fin 2 → ℂ)
    (h1 : M *ᵥ pair x flat = 0) (h2 : M *ᵥ pair x knocked = 0) (b : Fin 2) :
    M *ᵥ pair x (Pi.single b 1) = 0 := by
  fin_cases b
  · show M *ᵥ pair x (Pi.single 0 1) = 0
    rw [← knocked_less_i_flat_is_ring_zero_alone, pair_sub_right, pair_smul_right, mulVec_sub, mulVec_smul,
      h1, h2, smul_zero, sub_zero]
  · show M *ᵥ pair x (Pi.single 1 1) = 0
    rw [← flat_less_knocked_is_ring_one_alone, pair_sub_right, mulVec_sub, h1, h2, sub_zero]

/-- 2. The same in the first member. -/
theorem first_flat_and_knocked_give_either_ring (M : Matrix J J ℂ) (y : Fin 2 → ℂ)
    (h1 : M *ᵥ pair flat y = 0) (h2 : M *ᵥ pair knocked y = 0) (a : Fin 2) :
    M *ᵥ pair (Pi.single a 1) y = 0 := by
  fin_cases a
  · show M *ᵥ pair (Pi.single 0 1) y = 0
    rw [← knocked_less_i_flat_is_ring_zero_alone, pair_sub_left, pair_smul_left, mulVec_sub, mulVec_smul,
      h1, h2, smul_zero, sub_zero]
  · show M *ᵥ pair (Pi.single 1 1) y = 0
    rw [← flat_less_knocked_is_ring_one_alone, pair_sub_left, mulVec_sub, h1, h2, sub_zero]

/-- 3. The blocked reference of a phase outcome is c times the other outcome's direction. -/
theorem the_blocked_reference_is_c_times_the_other_direction (a : Fin 2) : blocked a = c • uOut (other a) := by
  fin_cases a <;> funext j <;> fin_cases j <;> simp [blocked, uOut, other] <;> ring

/-- The corner selection of ring b sends the pairs with the other ring to nought. -/
theorem the_corner_selection_sends_the_other_ring_to_nought (b b' : Fin 2) (hb : b' ≠ b) (x : Fin 2 → ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b) *ᵥ pair x (Pi.single b' 1) = 0 := by
  rw [Kronecker_acts_on_a_pair_member_by_member]
  have : Qsel b *ᵥ Pi.single b' 1 = 0 := by
    funext j; fin_cases b <;> fin_cases b' <;> fin_cases j <;> simp_all [Qsel, Q0, Q1, mulVec, dotProduct]
  rw [this]; funext p; simp [pair]

/-- The corner selection of ring a in the first member sends the pairs with the other ring to nought. -/
theorem the_first_corner_selection_sends_the_other_ring_to_nought (a a' : Fin 2) (ha : a' ≠ a)
    (y : Fin 2 → ℂ) : (Qsel a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ pair (Pi.single a' 1) y = 0 := by
  rw [Kronecker_acts_on_a_pair_member_by_member]
  have : Qsel a *ᵥ Pi.single a' 1 = 0 := by
    funext j; fin_cases a <;> fin_cases a' <;> fin_cases j <;> simp_all [Qsel, Q0, Q1, mulVec, dotProduct]
  rw [this]; funext p; simp [pair]

theorem the_other_of_two_is_other (a a' : Fin 2) (h : a' ≠ a) : a' = other a := by
  fin_cases a <;> fin_cases a' <;> simp_all [other]

/-- 5. Phase then coordinate: each outcome sends every other direction to nought. -/
theorem phase_then_coordinate_outcomes_send_the_other_directions_to_nought (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hE : PhaseThenCoordinate E) (a b a' b' : Fin 2) (h : a' ≠ a ∨ b' ≠ b) :
    E a b *ᵥ pair (uOut a') (Pi.single b' 1) = 0 := by
  obtain ⟨hpos, hcg, hdark⟩ := hE
  rcases h with ha | hb
  · have k1 := a_positive_test_dark_at_a_joint_sends_it_to_nought (hpos a b) (hdark a b).1
    have k2 := a_positive_test_dark_at_a_joint_sends_it_to_nought (hpos a b) (hdark a b).2
    have k := second_flat_and_knocked_give_either_ring _ _ k1 k2 b'
    rw [the_blocked_reference_is_c_times_the_other_direction, pair_smul_left, mulVec_smul] at k
    rw [the_other_of_two_is_other a a' ha]
    exact (smul_eq_zero.mp k).resolve_left c_is_not_nought
  · have hsum := the_corner_selection_sends_the_other_ring_to_nought b b' hb (uOut a')
    rw [← hcg b] at hsum
    have := two_positive_tests_whose_sum_sends_a_joint_to_nought_each_send_it_to_nought (hpos 0 b) (hpos 1 b) hsum
    fin_cases a
    · exact this.1
    · exact this.2

/-- 5. Coordinate then phase: each outcome sends every other direction to nought. -/
theorem coordinate_then_phase_outcomes_send_the_other_directions_to_nought (F : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hF : CoordinateThenPhase F) (a b a' b' : Fin 2) (h : a' ≠ a ∨ b' ≠ b) :
    F a b *ᵥ pair (Pi.single a' 1) (uOut b') = 0 := by
  obtain ⟨hpos, hcg, hdark⟩ := hF
  rcases h with ha | hb
  · have hsum := the_first_corner_selection_sends_the_other_ring_to_nought a a' ha (uOut b')
    rw [← hcg a] at hsum
    have := two_positive_tests_whose_sum_sends_a_joint_to_nought_each_send_it_to_nought (hpos a 0) (hpos a 1) hsum
    fin_cases b
    · exact this.1
    · exact this.2
  · have k1 := a_positive_test_dark_at_a_joint_sends_it_to_nought (hpos a b) (hdark a b).1
    have k2 := a_positive_test_dark_at_a_joint_sends_it_to_nought (hpos a b) (hdark a b).2
    have k := first_flat_and_knocked_give_either_ring _ _ k1 k2 a'
    rw [the_blocked_reference_is_c_times_the_other_direction, pair_smul_right, mulVec_smul] at k
    rw [the_other_of_two_is_other b b' hb]
    exact (smul_eq_zero.mp k).resolve_left c_is_not_nought

/-- 4. Four outcomes that send every other direction of a set to nought and sum to the unit act on it as the
targets do; if the set fixes matrices, the outcomes are the targets. -/
theorem four_outcomes_sending_the_other_directions_to_nought_and_summing_to_the_unit_are_fixed
    (E T : Fin 2 → Fin 2 → Matrix J J ℂ) (w : Fin 2 → Fin 2 → J → ℂ)
    (hsum : E 0 0 + E 0 1 + E 1 0 + E 1 1 = 1)
    (hkill : ∀ a b a' b', (a' ≠ a ∨ b' ≠ b) → E a b *ᵥ w a' b' = 0)
    (htarget : ∀ a b a' b', T a b *ᵥ w a' b' = if a' = a ∧ b' = b then w a b else 0)
    (hspan : ∀ M N : Matrix J J ℂ, (∀ a b, M *ᵥ w a b = N *ᵥ w a b) → M = N) (a b : Fin 2) :
    E a b = T a b := by
  apply hspan
  intro a' b'
  rw [htarget]
  by_cases h : a' = a ∧ b' = b
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    have c00 : E 0 0 *ᵥ w 0 0 = w 0 0 := by
      have e := congrArg (· *ᵥ w 0 0) hsum
      simp only [add_mulVec, one_mulVec] at e
      rwa [hkill 0 1 0 0 (by decide), hkill 1 0 0 0 (by decide), hkill 1 1 0 0 (by decide), add_zero, add_zero,
        add_zero] at e
    have c01 : E 0 1 *ᵥ w 0 1 = w 0 1 := by
      have e := congrArg (· *ᵥ w 0 1) hsum
      simp only [add_mulVec, one_mulVec] at e
      rwa [hkill 0 0 0 1 (by decide), hkill 1 0 0 1 (by decide), hkill 1 1 0 1 (by decide), zero_add, add_zero,
        add_zero] at e
    have c10 : E 1 0 *ᵥ w 1 0 = w 1 0 := by
      have e := congrArg (· *ᵥ w 1 0) hsum
      simp only [add_mulVec, one_mulVec] at e
      rwa [hkill 0 0 1 0 (by decide), hkill 0 1 1 0 (by decide), hkill 1 1 1 0 (by decide), zero_add, zero_add,
        add_zero] at e
    have c11 : E 1 1 *ᵥ w 1 1 = w 1 1 := by
      have e := congrArg (· *ᵥ w 1 1) hsum
      simp only [add_mulVec, one_mulVec] at e
      rwa [hkill 0 0 1 1 (by decide), hkill 0 1 1 1 (by decide), hkill 1 0 1 1 (by decide), zero_add, zero_add,
        zero_add] at e
    fin_cases a' <;> fin_cases b'
    exacts [c00, c01, c10, c11]
  · rw [if_neg h]
    exact hkill a b a' b' (not_and_or.mp h)

/-- The phase outcomes on their directions. -/
theorem the_phase_outcomes_on_their_directions (a a' : Fin 2) :
    Pout a *ᵥ uOut a' = if a' = a then uOut a else 0 := by
  funext j
  fin_cases a <;> fin_cases a' <;> fin_cases j <;>
    simp [Pout, Pph, uOut, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] <;>
    first
    | ring1
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- The coordinate selections on the rings. -/
theorem the_coordinate_selections_on_the_rings (b b' : Fin 2) :
    Qsel b *ᵥ Pi.single b' 1 = if b' = b then Pi.single b 1 else 0 := by
  funext j
  fin_cases b <;> fin_cases b' <;> fin_cases j <;> simp [Qsel, Q0, Q1, mulVec, dotProduct]

theorem pair_zero_left (y : Fin 2 → ℂ) : pair 0 y = 0 := by funext p; simp [pair]

theorem pair_zero_right (x : Fin 2 → ℂ) : pair x 0 = 0 := by funext p; simp [pair]

/-- Ring 0 alone and ring 1 alone from the outcome directions. -/
theorem ring_zero_alone_from_the_directions : (Pi.single 0 1 : Fin 2 → ℂ) = (1 / 2 : ℂ) • (uOut 0 + uOut 1) := by
  funext j; fin_cases j
  · simp [uOut]; norm_num
  · simp [uOut]

theorem ring_one_alone_from_the_directions : (Pi.single 1 1 : Fin 2 → ℂ) = (I / 2 : ℂ) • (uOut 0 - uOut 1) := by
  funext j; fin_cases j
  · simp [uOut]
  · simp [uOut]
    linear_combination Complex.I_sq

theorem a_corner_alone_is_a_pair_of_rings_alone (i j : Fin 2) :
    (Pi.single (i, j) 1 : J → ℂ) = pair (Pi.single i 1) (Pi.single j 1) := by
  funext q; rcases q with ⟨k, l⟩
  by_cases hk : k = i <;> by_cases hl : l = j <;> simp [pair, hk, hl]

theorem matrices_agreeing_on_the_phase_coordinate_directions_are_equal (M N : Matrix J J ℂ)
    (h : ∀ a b, M *ᵥ pair (uOut a) (Pi.single b 1) = N *ᵥ pair (uOut a) (Pi.single b 1)) : M = N := by
  apply ext_of_mulVec_single
  rintro ⟨i, j⟩
  rw [a_corner_alone_is_a_pair_of_rings_alone]
  fin_cases i
  · show M *ᵥ pair (Pi.single 0 1) (Pi.single j 1) = N *ᵥ pair (Pi.single 0 1) (Pi.single j 1)
    rw [ring_zero_alone_from_the_directions, pair_smul_left, pair_add_left, mulVec_smul, mulVec_smul, mulVec_add,
      mulVec_add, h 0 j, h 1 j]
  · show M *ᵥ pair (Pi.single 1 1) (Pi.single j 1) = N *ᵥ pair (Pi.single 1 1) (Pi.single j 1)
    rw [ring_one_alone_from_the_directions, pair_smul_left, pair_sub_left, mulVec_smul, mulVec_smul, mulVec_sub,
      mulVec_sub, h 0 j, h 1 j]

theorem matrices_agreeing_on_the_coordinate_phase_directions_are_equal (M N : Matrix J J ℂ)
    (h : ∀ a b, M *ᵥ pair (Pi.single a 1) (uOut b) = N *ᵥ pair (Pi.single a 1) (uOut b)) : M = N := by
  apply ext_of_mulVec_single
  rintro ⟨i, j⟩
  rw [a_corner_alone_is_a_pair_of_rings_alone]
  fin_cases j
  · show M *ᵥ pair (Pi.single i 1) (Pi.single 0 1) = N *ᵥ pair (Pi.single i 1) (Pi.single 0 1)
    rw [ring_zero_alone_from_the_directions, pair_smul_right, pair_add_right, mulVec_smul, mulVec_smul,
      mulVec_add, mulVec_add, h i 0, h i 1]
  · show M *ᵥ pair (Pi.single i 1) (Pi.single 1 1) = N *ᵥ pair (Pi.single i 1) (Pi.single 1 1)
    rw [ring_one_alone_from_the_directions, pair_smul_right, pair_sub_right, mulVec_smul, mulVec_smul,
      mulVec_sub, mulVec_sub, h i 0, h i 1]

/-- 5. Phase then coordinate: the four outcomes are the products. -/
theorem phase_then_coordinate_outcomes_are_the_products (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hE : PhaseThenCoordinate E) (a b : Fin 2) : E a b = Pout a ⊗ₖ Qsel b := by
  have hsum : E 0 0 + E 0 1 + E 1 0 + E 1 1 = 1 := by
    have h0 := hE.2.1 0
    have h1 := hE.2.1 1
    calc E 0 0 + E 0 1 + E 1 0 + E 1 1 = (E 0 0 + E 1 0) + (E 0 1 + E 1 1) := by abel
      _ = 1 := by
        rw [h0, h1, ← kronecker_add]
        have : Qsel 0 + Qsel 1 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Qsel, Q0, Q1]
        rw [this, one_kronecker_one]
  refine four_outcomes_sending_the_other_directions_to_nought_and_summing_to_the_unit_are_fixed E
    (fun a b => Pout a ⊗ₖ Qsel b) (fun a b => pair (uOut a) (Pi.single b 1)) hsum
    (phase_then_coordinate_outcomes_send_the_other_directions_to_nought E hE) ?_
    matrices_agreeing_on_the_phase_coordinate_directions_are_equal a b
  intro a b a' b'
  simp only [Kronecker_acts_on_a_pair_member_by_member, the_phase_outcomes_on_their_directions,
    the_coordinate_selections_on_the_rings]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb, pair_zero_left, pair_zero_right]

/-- 5. Coordinate then phase: the four outcomes are the products. -/
theorem coordinate_then_phase_outcomes_are_the_products (F : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hF : CoordinateThenPhase F) (a b : Fin 2) : F a b = Qsel a ⊗ₖ Pout b := by
  have hsum : F 0 0 + F 0 1 + F 1 0 + F 1 1 = 1 := by
    rw [hF.2.1 0, add_assoc, hF.2.1 1, ← add_kronecker]
    have : Qsel 0 + Qsel 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Qsel, Q0, Q1]
    rw [this, one_kronecker_one]
  refine four_outcomes_sending_the_other_directions_to_nought_and_summing_to_the_unit_are_fixed F
    (fun a b => Qsel a ⊗ₖ Pout b) (fun a b => pair (Pi.single a 1) (uOut b)) hsum
    (coordinate_then_phase_outcomes_send_the_other_directions_to_nought F hF) ?_
    matrices_agreeing_on_the_coordinate_phase_directions_are_equal a b
  intro a b a' b'
  simp only [Kronecker_acts_on_a_pair_member_by_member, the_phase_outcomes_on_their_directions,
    the_coordinate_selections_on_the_rings]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb, pair_zero_left, pair_zero_right]

/-- The phase outcomes are halves of rank-one effects on their directions. -/
theorem the_phase_outcomes_are_halves_on_their_directions (a : Fin 2) :
    Pout a = (1 / 2 : ℂ) • vecMulVec (uOut a) (star (uOut a)) := by
  ext i k
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [Pout, Pph, uOut, vecMulVec, Matrix.sub_apply] <;> ring1

/-- The coordinate selections are rank-one effects on the rings. -/
theorem the_coordinate_selections_are_rank_one (b : Fin 2) :
    Qsel b = vecMulVec (Pi.single b 1) (star (Pi.single b 1 : Fin 2 → ℂ)) := by
  ext j l
  fin_cases b <;> fin_cases j <;> fin_cases l <;> simp [Qsel, Q0, Q1, vecMulVec]

/-- 6. Each product of a phase outcome and a coordinate selection is rank one. -/
theorem a_product_of_a_phase_outcome_and_a_coordinate_selection_is_rank_one (a b : Fin 2) :
    Pout a ⊗ₖ Qsel b
      = vecMulVec (pair (c • uOut a) (Pi.single b 1)) (star (pair (c • uOut a) (Pi.single b 1))) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kroneckerMap_apply, the_phase_outcomes_are_halves_on_their_directions,
    the_coordinate_selections_are_rank_one]
  simp only [Matrix.smul_apply, vecMulVec, of_apply, pair, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul']
  linear_combination (-(uOut a i * star (uOut a k) * ((Pi.single b 1 : Fin 2 → ℂ) j *
    star ((Pi.single b 1 : Fin 2 → ℂ) l)))) * lit_value_squared

/-- 6. Each product of a coordinate selection and a phase outcome is rank one. -/
theorem a_product_of_a_coordinate_selection_and_a_phase_outcome_is_rank_one (a b : Fin 2) :
    Qsel a ⊗ₖ Pout b
      = vecMulVec (pair (Pi.single a 1) (c • uOut b)) (star (pair (Pi.single a 1) (c • uOut b))) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kroneckerMap_apply, the_phase_outcomes_are_halves_on_their_directions,
    the_coordinate_selections_are_rank_one]
  simp only [Matrix.smul_apply, vecMulVec, of_apply, pair, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul']
  linear_combination (-(uOut b j * star (uOut b l) * ((Pi.single a 1 : Fin 2 → ℂ) i *
    star ((Pi.single a 1 : Fin 2 → ℂ) k)))) * lit_value_squared

/-- A phase outcome reads nought at its blocked reference. -/
theorem a_phase_outcome_reads_nought_at_its_blocked_reference (a : Fin 2) : lread (blocked a) (Pout a) = 0 := by
  have ho : other a ≠ a := by fin_cases a <;> simp [other]
  rw [lread, the_blocked_reference_is_c_times_the_other_direction, mulVec_smul,
    the_phase_outcomes_on_their_directions, if_neg ho, smul_zero, dotProduct_zero]

/-- 6. The products meet the premises: phase then coordinate. -/
theorem the_products_meet_the_phase_then_coordinate_premises :
    PhaseThenCoordinate (fun a b => Pout a ⊗ₖ Qsel b) := by
  refine ⟨fun a b => ?_, fun b => ?_, fun a b => ⟨?_, ?_⟩⟩
  · show (Pout a ⊗ₖ Qsel b).PosSemidef
    rw [a_product_of_a_phase_outcome_and_a_coordinate_selection_is_rank_one]
    exact posSemidef_vecMulVec_self_star _
  · show Pout 0 ⊗ₖ Qsel b + Pout 1 ⊗ₖ Qsel b = 1 ⊗ₖ Qsel b
    rw [← add_kronecker]
    simp [Pout]
  · rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      a_phase_outcome_reads_nought_at_its_blocked_reference, zero_mul]
  · rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      a_phase_outcome_reads_nought_at_its_blocked_reference, zero_mul]

/-- 6. The products meet the premises: coordinate then phase. -/
theorem the_products_meet_the_coordinate_then_phase_premises :
    CoordinateThenPhase (fun a b => Qsel a ⊗ₖ Pout b) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a b => ⟨?_, ?_⟩⟩
  · show (Qsel a ⊗ₖ Pout b).PosSemidef
    rw [a_product_of_a_coordinate_selection_and_a_phase_outcome_is_rank_one]
    exact posSemidef_vecMulVec_self_star _
  · show Qsel a ⊗ₖ Pout 0 + Qsel a ⊗ₖ Pout 1 = Qsel a ⊗ₖ 1
    rw [← kronecker_add]
    simp [Pout]
  · rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      a_phase_outcome_reads_nought_at_its_blocked_reference, mul_zero]
  · rw [on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings,
      a_phase_outcome_reads_nought_at_its_blocked_reference, mul_zero]

/-- 6. The four zero tests do not meet the premises. -/
theorem the_four_zero_tests_do_not_meet_the_premises :
    ¬ PhaseThenCoordinate (fun _ _ => 0) ∧ ¬ CoordinateThenPhase (fun _ _ => 0) := by
  refine ⟨fun ⟨_, h, _⟩ => ?_, fun ⟨_, h, _⟩ => ?_⟩
  · have := congrFun (congrFun (h 0) (0, 0)) (0, 0)
    simp [Qsel, Q0, kroneckerMap_apply] at this
  · have := congrFun (congrFun (h 0) (0, 0)) (0, 0)
    simp [Qsel, Q0, kroneckerMap_apply] at this

/-- 7. The signed sum of the products of phase outcomes and coordinate selections is Y with Z. -/
theorem the_signed_sum_of_phase_then_coordinate_products_is_Y_with_Z :
    yzOf (fun a b => Pout a ⊗ₖ Qsel b) = Ym ⊗ₖ Zm := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [yzOf, Fin.sum_univ_two, sgnY, sgnZ, Pout, Pph, Qsel, Q0, Q1, Ym, Zm, kroneckerMap_apply,
      Matrix.sub_apply] <;> ring1

/-- 7. The signed sum of the products of coordinate selections and phase outcomes is Z with Y. -/
theorem the_signed_sum_of_coordinate_then_phase_products_is_Z_with_Y :
    zyOf (fun a b => Qsel a ⊗ₖ Pout b) = Zm ⊗ₖ Ym := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [zyOf, Fin.sum_univ_two, sgnY, sgnZ, Pout, Pph, Qsel, Q0, Q1, Ym, Zm, kroneckerMap_apply,
      Matrix.sub_apply] <;> ring1

/-- 7. So, on any four outcomes meeting the premises, the signed sums are Y with Z and Z with Y. -/
theorem so_on_outcomes_meeting_the_premises_the_signed_sums_are_Y_with_Z_and_Z_with_Y
    (E F : Fin 2 → Fin 2 → Matrix J J ℂ) (hE : PhaseThenCoordinate E) (hF : CoordinateThenPhase F) :
    yzOf E = Ym ⊗ₖ Zm ∧ zyOf F = Zm ⊗ₖ Ym := by
  have eE : E = fun a b => Pout a ⊗ₖ Qsel b := funext fun a => funext fun b =>
    phase_then_coordinate_outcomes_are_the_products E hE a b
  have eF : F = fun a b => Qsel a ⊗ₖ Pout b := funext fun a => funext fun b =>
    coordinate_then_phase_outcomes_are_the_products F hF a b
  rw [eE, eF]
  exact ⟨the_signed_sum_of_phase_then_coordinate_products_is_Y_with_Z,
    the_signed_sum_of_coordinate_then_phase_products_is_Z_with_Y⟩

/-- 7. So the met joint reads crossed two on any outcomes meeting the premises. -/
theorem so_the_met_joint_reads_crossed_two_on_outcomes_fixed_natively
    (E F : Fin 2 → Fin 2 → Matrix J J ℂ) (hE : PhaseThenCoordinate E) (hF : CoordinateThenPhase F) :
    (jread met (yzOf E) + jread met (zyOf F)).re = 2 := by
  obtain ⟨e1, e2⟩ := so_on_outcomes_meeting_the_premises_the_signed_sums_are_Y_with_Z_and_Z_with_Y E F hE hF
  rw [e1, e2]
  exact the_met_joint_reads_crossed_two

/-- 7. And every mixture of pairs reads at most one on them. -/
theorem and_every_mixture_of_pairs_reads_at_most_one_on_them (E F : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hE : PhaseThenCoordinate E) (hF : CoordinateThenPhase F) {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixRead w xs ys (yzOf E) + mixRead w xs ys (zyOf F) ≤ 1 := by
  obtain ⟨e1, e2⟩ := so_on_outcomes_meeting_the_premises_the_signed_sums_are_Y_with_Z_and_Z_with_Y E F hE hF
  rw [e1, e2]
  exact (every_mixture_of_pairs_gives_at_most_one w xs ys hw hs hx hy).1

end APFSib.NativeJointTests
