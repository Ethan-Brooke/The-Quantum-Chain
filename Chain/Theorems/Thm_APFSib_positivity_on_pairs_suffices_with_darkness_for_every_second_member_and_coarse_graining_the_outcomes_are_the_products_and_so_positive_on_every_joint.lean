/-
APF Foundation Ledger — private research, Sib
name: APFSib_positivity_on_pairs_suffices_with_darkness_for_every_second_member_and_coarse_graining_the_outcomes_are_the_products_and_so_positive_on_every_joint
title: Positivity on pairs suffices: with darkness for every second member and coarse-graining, the outcomes are the products, and so positive on every joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:34): "Check msgs then push ahead". His question of 13:15, "Does positivity come with
 additivity?". This seat's packets 4790e09 and cdd96d9, and the locality packet (Closet 7a8b0ae).
status: theorems on supplied definitions and on the packets named.
statement:
 1. Along a line through a joint that reads nought, a test that reads nought or more on the line reads nought between
    the joint and the line's direction.
 2. A test that reads nought or more on every pair and nought at every pair of one first member with any second member
    sends all those pairs to nought; the same with the members' roles exchanged.
 3. If two tests read nought or more on every pair and sum to one that reads nought on a pair, each reads nought there.
 4. So four joint outcomes that read nought or more on every pair, sum over the phase outcome to the corner selection,
    and read nought at every pair of the first member's blocked reference with any second member are the products of
    the phase effects and the coordinate selections; the same with the roles exchanged.
 5. So each is positive on every joint, not only on pairs. They meet the premises of the native joint-test packet, and
    the met joint reads crossed two on them.
 6. Darkness for every second member follows from executability with Seeker 313's `possible` using positivity on pairs
    alone.
note: This answers the author's question "Does positivity come with additivity?" further than cdd96d9 did. There, positivity
 on every joint was a premise, and the exchange of the two members showed that positivity on pairs alone is weaker in
 general. Here, with darkness for every second member (which executability gives) and coarse-graining, positivity on
 pairs suffices, and positivity on every joint follows as a consequence. So P10's sums are not needed to make the tests
 positive; the joint being sums of pairs is used only to fix a matrix by its action on pairs. No count change is
 claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_TheSesquilinearFormOfAJointTestAndOutcomesNonnegativeOnEveryPair
import Theorems.Thm_APFSib_where_the_three_premises_come_from_positivity_needs_the_sums_coarse_graining_is_the_split_identity_with_a_hold_darkness_is_what_executes

set_option autoImplicit false

namespace APFSib.PairsSuffice

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.NativeTests APFSib.Locality APFSib.NativeJointTests
open scoped Kronecker ComplexOrder

/-- The reading of a joint moved along another. -/
theorem the_reading_along_a_line (E : Matrix J J ℂ) (p q : J → ℂ) (s : ℂ) :
    jread (p + s • q) E = jread p E + s * sform E p q + star s * sform E q p + star s * s * jread q E := by
  simp only [jread, sform, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, star_add, star_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- A real quadratic, nought or more everywhere, with no constant term has no linear term. -/
theorem no_linear_term (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b) : a = 0 := by
  have k := h (-a / (b ^ 2 + 2))
  have hb : 0 < b ^ 2 + 2 := by positivity
  have e : -a / (b ^ 2 + 2) * a + (-a / (b ^ 2 + 2)) ^ 2 * b = a ^ 2 * (b - (b ^ 2 + 2)) / (b ^ 2 + 2) ^ 2 := by
    field_simp; ring
  rw [e] at k
  have hneg : b - (b ^ 2 + 2) < 0 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have hk : 0 ≤ a ^ 2 * (b - (b ^ 2 + 2)) := by
    rcases div_nonneg_iff.mp k with ⟨u, _⟩ | ⟨_, v⟩
    · exact u
    · nlinarith [sq_nonneg (b ^ 2 + 2), v]
  have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- 1. Along a line through a joint that reads nought, a test reading nought or more on the line reads nought between
the joint and the line's direction. -/
theorem nought_between_a_dark_joint_and_a_line_through_it (E : Matrix J J ℂ) (p q : J → ℂ) (hp : jread p E = 0)
    (h : ∀ s : ℂ, 0 ≤ jread (p + s • q) E) : sform E q p = 0 ∧ sform E p q = 0 := by
  set α := sform E p q with hα
  set β := sform E q p with hβ
  set γ := jread q E with hγ
  have key : ∀ s : ℂ, 0 ≤ s * α + star s * β + star s * s * γ := by
    intro s; have := h s; rwa [the_reading_along_a_line, hp, zero_add] at this
  have kr : ∀ t : ℝ, 0 ≤ t * (α + β).re + t ^ 2 * γ.re ∧ 0 = t * (α + β).im + t ^ 2 * γ.im := by
    intro t
    have k := key (t : ℂ)
    have e : (t : ℂ) * α + star (t : ℂ) * β + star (t : ℂ) * (t : ℂ) * γ
        = (t : ℂ) * (α + β) + ((t ^ 2 : ℝ) : ℂ) * γ := by
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [e, Complex.nonneg_iff] at k
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at k
    exact ⟨k.1, k.2⟩
  have ki : ∀ t : ℝ, 0 ≤ t * (-(α - β).im) + t ^ 2 * γ.re ∧ 0 = t * (α - β).re + t ^ 2 * γ.im := by
    intro t
    have k := key (I * t)
    have e : I * (t : ℂ) * α + star (I * (t : ℂ)) * β + star (I * (t : ℂ)) * (I * t) * γ
        = (t : ℂ) * (I * (α - β)) + ((t ^ 2 : ℝ) : ℂ) * γ := by
      have hI : (star I : ℂ) = -I := Complex.conj_I
      simp only [star_mul', hI, Complex.star_def, Complex.conj_ofReal]
      push_cast
      linear_combination (-(t : ℂ) ^ 2 * γ) * Complex.I_sq
    rw [e, Complex.nonneg_iff] at k
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re,
      Complex.I_mul_im] at k
    exact ⟨k.1, k.2⟩
  have hg : γ.im = 0 := by have h1 := (kr 1).2; have h2 := (kr (-1)).2; nlinarith
  have hsi : (α + β).im = 0 := by have h1 := (kr 1).2; nlinarith
  have hdr : (α - β).re = 0 := by have h1 := (ki 1).2; nlinarith
  have hsr : (α + β).re = 0 := no_linear_term _ _ fun t => (kr t).1
  have hdi : (α - β).im = 0 := by
    have := no_linear_term _ _ fun t => (ki t).1
    linarith
  have hs : α + β = 0 := Complex.ext (by rw [hsr, Complex.zero_re]) (by rw [hsi, Complex.zero_im])
  have hd : α - β = 0 := Complex.ext (by rw [hdr, Complex.zero_re]) (by rw [hdi, Complex.zero_im])
  constructor
  · linear_combination (1 / 2 : ℂ) * hs - (1 / 2 : ℂ) * hd
  · linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hd

/-- The test read between pairs, through the second members. -/
theorem the_cross_view_reads_the_test_between_pairs (E : Matrix J J ℂ) (z w x0 y : Fin 2 → ℂ) :
    sform E (pair z w) (pair x0 y) = star w ⬝ᵥ (crossView E z x0 *ᵥ y) := by
  simp only [sform, crossView, pair, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply,
    Pi.star_apply, star_mul']
  ring

/-- The test read between pairs, through the first members. -/
theorem the_cross_view_reads_the_test_between_pairs_through_the_first_members (E : Matrix J J ℂ) (z w x y0 : Fin 2 → ℂ) :
    sform E (pair z w) (pair x y0) = star z ⬝ᵥ (crossViewFirst E w y0 *ᵥ x) := by
  simp only [sform, crossViewFirst, pair, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply,
    Pi.star_apply, star_mul']
  ring

theorem a_corner_read_against_a_joint_is_its_entry (u : J → ℂ) (i j : Fin 2) :
    star (pair (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ u = u (i, j) := by
  rw [← a_corner_alone_is_a_pair_of_rings_alone]
  simp [dotProduct, Pi.single_apply]

/-- 2. Darkness for every second member sends the pairs to nought. -/
theorem dark_for_every_second_member_sends_to_nought (E : Matrix J J ℂ)
    (hpos : ∀ x y : Fin 2 → ℂ, 0 ≤ jread (pair x y) E) (x0 : Fin 2 → ℂ)
    (hdark : ∀ y, jread (pair x0 y) E = 0) (y : Fin 2 → ℂ) : E *ᵥ pair x0 y = 0 := by
  have ha : ∀ z y' : Fin 2 → ℂ, sform E (pair z y') (pair x0 y') = 0 := by
    intro z y'
    refine (nought_between_a_dark_joint_and_a_line_through_it E (pair x0 y') (pair z y') (hdark y')
      fun s => ?_).1
    rw [← pair_smul_left, ← pair_add_left]; exact hpos _ _
  have hv : ∀ z : Fin 2 → ℂ, crossView E z x0 = 0 := by
    intro z
    apply two_matrices_every_member_reads_alike_are_equal
    intro y'
    rw [← the_cross_view_reads_the_test_between_pairs, ha]
    simp
  funext q
  rcases q with ⟨i, j⟩
  have h := the_cross_view_reads_the_test_between_pairs E (Pi.single i 1) (Pi.single j 1) x0 y
  rw [hv, zero_mulVec, dotProduct_zero, sform, a_corner_read_against_a_joint_is_its_entry] at h
  simpa using h

/-- 2. Darkness for every first member sends the pairs to nought. -/
theorem dark_for_every_first_member_sends_to_nought (E : Matrix J J ℂ)
    (hpos : ∀ x y : Fin 2 → ℂ, 0 ≤ jread (pair x y) E) (y0 : Fin 2 → ℂ)
    (hdark : ∀ x, jread (pair x y0) E = 0) (x : Fin 2 → ℂ) : E *ᵥ pair x y0 = 0 := by
  have ha : ∀ x' w : Fin 2 → ℂ, sform E (pair x' w) (pair x' y0) = 0 := by
    intro x' w
    refine (nought_between_a_dark_joint_and_a_line_through_it E (pair x' y0) (pair x' w) (hdark x')
      fun s => ?_).1
    rw [← pair_smul_right, ← pair_add_right]; exact hpos _ _
  have hv : ∀ w : Fin 2 → ℂ, crossViewFirst E w y0 = 0 := by
    intro w
    apply two_matrices_every_member_reads_alike_are_equal
    intro x'
    rw [← the_cross_view_reads_the_test_between_pairs_through_the_first_members, ha]
    simp
  funext q
  rcases q with ⟨i, j⟩
  have h := the_cross_view_reads_the_test_between_pairs_through_the_first_members E (Pi.single i 1) (Pi.single j 1) x y0
  rw [hv, zero_mulVec, dotProduct_zero, sform, a_corner_read_against_a_joint_is_its_entry] at h
  simpa using h

/-- 3. Two numbers nought or more summing to nought are nought. -/
theorem two_numbers_nought_or_more_summing_to_nought_are_nought {u w : ℂ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : u + w = 0) : u = 0 ∧ w = 0 := by
  rw [Complex.nonneg_iff] at hu hw
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.add_re, Complex.zero_re] at hre
  rw [Complex.add_im, Complex.zero_im] at him
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp only [Complex.zero_re, Complex.zero_im] <;> linarith [hu.1, hu.2, hw.1, hw.2]

theorem a_joint_reads_a_sum_of_tests_as_the_sum (v : J → ℂ) (M N : Matrix J J ℂ) :
    jread v (M + N) = jread v M + jread v N := by
  simp [jread, add_mulVec, dotProduct_add]

/-- 4. On pairs, phase then coordinate: the four outcomes are the products. -/
theorem on_pairs_phase_then_coordinate_outcomes_are_the_products (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hE : PairsPhaseThenCoordinate E) (a b : Fin 2) : E a b = Pout a ⊗ₖ Qsel b := by
  obtain ⟨hpos, hcg, hdark⟩ := hE
  have hsum : E 0 0 + E 0 1 + E 1 0 + E 1 1 = 1 := by
    calc E 0 0 + E 0 1 + E 1 0 + E 1 1 = (E 0 0 + E 1 0) + (E 0 1 + E 1 1) := by abel
      _ = 1 := by
        rw [hcg 0, hcg 1, ← kronecker_add]
        have : Qsel 0 + Qsel 1 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Qsel, Q0, Q1]
        rw [this, one_kronecker_one]
  have hkill : ∀ a b a' b' : Fin 2, (a' ≠ a ∨ b' ≠ b) → E a b *ᵥ pair (uOut a') (Pi.single b' 1) = 0 := by
    intro a b a' b' h
    rcases h with ha | hb
    · have k := dark_for_every_second_member_sends_to_nought (E a b) (hpos a b) (blocked a) (hdark a b)
        (Pi.single b' 1)
      rw [the_blocked_reference_is_c_times_the_other_direction, pair_smul_left, mulVec_smul] at k
      rw [the_other_of_two_is_other a a' ha]
      exact (smul_eq_zero.mp k).resolve_left c_is_not_nought
    · have hz : ∀ x : Fin 2 → ℂ, jread (pair x (Pi.single b' 1)) (E 0 b) = 0 ∧
          jread (pair x (Pi.single b' 1)) (E 1 b) = 0 := by
        intro x
        apply two_numbers_nought_or_more_summing_to_nought_are_nought (hpos 0 b _ _) (hpos 1 b _ _)
        rw [← a_joint_reads_a_sum_of_tests_as_the_sum, hcg b,
          on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings]
        have : Qsel b *ᵥ Pi.single b' 1 = 0 := by rw [the_coordinate_selections_on_the_rings, if_neg hb]
        simp [lread, this]
      have hd : ∀ x : Fin 2 → ℂ, jread (pair x (Pi.single b' 1)) (E a b) = 0 := by
        intro x
        fin_cases a
        · exact (hz x).1
        · exact (hz x).2
      exact dark_for_every_first_member_sends_to_nought (E a b) (hpos a b) (Pi.single b' 1) hd (uOut a')
  refine four_outcomes_sending_the_other_directions_to_nought_and_summing_to_the_unit_are_fixed E
    (fun a b => Pout a ⊗ₖ Qsel b) (fun a b => pair (uOut a) (Pi.single b 1)) hsum hkill ?_
    matrices_agreeing_on_the_phase_coordinate_directions_are_equal a b
  intro a b a' b'
  simp only [Kronecker_acts_on_a_pair_member_by_member, the_phase_outcomes_on_their_directions,
    the_coordinate_selections_on_the_rings]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb, pair_zero_left, pair_zero_right]

/-- 4. On pairs, coordinate then phase: the four outcomes are the products. -/
theorem on_pairs_coordinate_then_phase_outcomes_are_the_products (F : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hF : PairsCoordinateThenPhase F) (a b : Fin 2) : F a b = Qsel a ⊗ₖ Pout b := by
  obtain ⟨hpos, hcg, hdark⟩ := hF
  have hsum : F 0 0 + F 0 1 + F 1 0 + F 1 1 = 1 := by
    rw [hcg 0, add_assoc, hcg 1, ← add_kronecker]
    have : Qsel 0 + Qsel 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Qsel, Q0, Q1]
    rw [this, one_kronecker_one]
  have hkill : ∀ a b a' b' : Fin 2, (a' ≠ a ∨ b' ≠ b) → F a b *ᵥ pair (Pi.single a' 1) (uOut b') = 0 := by
    intro a b a' b' h
    rcases h with ha | hb
    · have hz : ∀ y : Fin 2 → ℂ, jread (pair (Pi.single a' 1) y) (F a 0) = 0 ∧
          jread (pair (Pi.single a' 1) y) (F a 1) = 0 := by
        intro y
        apply two_numbers_nought_or_more_summing_to_nought_are_nought (hpos a 0 _ _) (hpos a 1 _ _)
        rw [← a_joint_reads_a_sum_of_tests_as_the_sum, hcg a,
          on_a_pair_the_reading_of_effects_side_by_side_is_the_product_of_the_members_readings]
        have : Qsel a *ᵥ Pi.single a' 1 = 0 := by rw [the_coordinate_selections_on_the_rings, if_neg ha]
        simp [lread, this]
      have hd : ∀ y : Fin 2 → ℂ, jread (pair (Pi.single a' 1) y) (F a b) = 0 := by
        intro y
        fin_cases b
        · exact (hz y).1
        · exact (hz y).2
      exact dark_for_every_second_member_sends_to_nought (F a b) (hpos a b) (Pi.single a' 1) hd (uOut b')
    · have k := dark_for_every_first_member_sends_to_nought (F a b) (hpos a b) (blocked b) (hdark a b)
        (Pi.single a' 1)
      rw [the_blocked_reference_is_c_times_the_other_direction, pair_smul_right, mulVec_smul] at k
      rw [the_other_of_two_is_other b b' hb]
      exact (smul_eq_zero.mp k).resolve_left c_is_not_nought
  refine four_outcomes_sending_the_other_directions_to_nought_and_summing_to_the_unit_are_fixed F
    (fun a b => Qsel a ⊗ₖ Pout b) (fun a b => pair (Pi.single a 1) (uOut b)) hsum hkill ?_
    matrices_agreeing_on_the_coordinate_phase_directions_are_equal a b
  intro a b a' b'
  simp only [Kronecker_acts_on_a_pair_member_by_member, the_phase_outcomes_on_their_directions,
    the_coordinate_selections_on_the_rings]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb, pair_zero_left, pair_zero_right]

/-- 5. So each is positive on every joint. -/
theorem so_each_phase_then_coordinate_outcome_is_positive_on_every_joint (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hE : PairsPhaseThenCoordinate E) (a b : Fin 2) : (E a b).PosSemidef := by
  rw [on_pairs_phase_then_coordinate_outcomes_are_the_products E hE,
    a_product_of_a_phase_outcome_and_a_coordinate_selection_is_rank_one]
  exact posSemidef_vecMulVec_self_star _

/-- 5. So each is positive on every joint, the other order. -/
theorem so_each_coordinate_then_phase_outcome_is_positive_on_every_joint (F : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hF : PairsCoordinateThenPhase F) (a b : Fin 2) : (F a b).PosSemidef := by
  rw [on_pairs_coordinate_then_phase_outcomes_are_the_products F hF,
    a_product_of_a_coordinate_selection_and_a_phase_outcome_is_rank_one]
  exact posSemidef_vecMulVec_self_star _

/-- 5. So they meet the native joint-test packet's premises, and the met joint reads crossed two on them. -/
theorem so_on_pairs_the_premises_of_the_native_packet_hold_and_the_met_joint_reads_crossed_two
    (E F : Fin 2 → Fin 2 → Matrix J J ℂ) (hE : PairsPhaseThenCoordinate E) (hF : PairsCoordinateThenPhase F) :
    PhaseThenCoordinate E ∧ CoordinateThenPhase F ∧ (jread met (yzOf E) + jread met (zyOf F)).re = 2 := by
  have h1 : PhaseThenCoordinate E :=
    ⟨so_each_phase_then_coordinate_outcome_is_positive_on_every_joint E hE, hE.2.1,
      fun a b => ⟨hE.2.2 a b flat, hE.2.2 a b knocked⟩⟩
  have h2 : CoordinateThenPhase F :=
    ⟨so_each_coordinate_then_phase_outcome_is_positive_on_every_joint F hF, hF.2.1,
      fun a b => ⟨hF.2.2 a b flat, hF.2.2 a b knocked⟩⟩
  exact ⟨h1, h2, so_the_met_joint_reads_crossed_two_on_outcomes_fixed_natively E F h1 h2⟩

/-- 6. Darkness from what executes, with positivity on pairs alone. -/
theorem darkness_from_what_executes_on_pairs (E : Matrix J J ℂ)
    (hpos : ∀ x y : Fin 2 → ℂ, 0 ≤ jread (pair x y) E) (Exec : (J → ℂ) → Prop)
    (ExecFirst : (Fin 2 → ℂ) → Prop) (hcomp : ∀ x y, Exec (pair x y) → ExecFirst x)
    (hposs : ∀ v, 0 < (jread v E).re → Exec v) (x : Fin 2 → ℂ) (hblock : ¬ ExecFirst x) (y : Fin 2 → ℂ) :
    jread (pair x y) E = 0 := by
  have hn := hpos x y
  rw [Complex.nonneg_iff] at hn
  have hre : (jread (pair x y) E).re = 0 := by
    rcases hn.1.lt_or_eq with h | h
    · exact absurd (hcomp x y (hposs _ h)) hblock
    · exact h.symm
  exact Complex.ext (by rw [hre, Complex.zero_re]) (by rw [Complex.zero_im]; exact hn.2.symm)

end APFSib.PairsSuffice
