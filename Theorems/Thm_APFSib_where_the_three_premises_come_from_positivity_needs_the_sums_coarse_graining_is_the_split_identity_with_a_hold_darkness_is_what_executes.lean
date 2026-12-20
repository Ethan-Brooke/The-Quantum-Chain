/-
APF Foundation Ledger — private research, Sib
name: APFSib_where_the_three_premises_come_from_positivity_needs_the_sums_coarse_graining_is_the_split_identity_with_a_hold_darkness_is_what_executes
title: Where the three premises come from: positivity needs the sums, coarse-graining is the split identity with a hold, darkness is what executes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:18): "Yes", after his questions of 13:15: "Coarse graining? We have epsilon here -
 that should help. Does positivity come with additivity? And darkness will come from that pair?" The native
 joint-test packet (Closet 4790e09), the locality packet (Closet 7a8b0ae), the held-meeting packet (Closet c62f8ea).
 Record 234 (a process that keeps no record costs nothing, a derived consequence). Seeker 313 (`possible`), 315 (two
 blocked controls), 316 and 316B (the same event across a split of the other outcome).
status: theorems on supplied definitions and on the packets named.
statement:
 1. Positivity. The exchange of the two members reads on a pair the size of the members' overlap, so nought or more
    on every pair; but the antisymmetric joint, a sum of two pairs, reads the unit as two and the exchange as minus
    two. So a test nonnegative on every pair need not be nonnegative on every joint. A self-adjoint test
    nonnegative on every joint, every sum of pairs, is positive.
 2. Coarse-graining. A step through the first member alone that keeps the unit's reading (a hold) leaves the second
    member's corner selection as it was, as an effect and in its reading on every joint; an additive step of the
    first member alone does too. So if the two phase outcomes add to the test of the same event with the first
    member's step unrecorded (the split identity), and that unrecorded step is a hold, coarse-graining follows.
 3. Darkness. If a joint outcome reads positively only where its history executes, and its history executes only
    where the first member's phase step does, then at a reference where that step cannot execute the outcome reads
    nought, whatever the second member.
 4. So the three premises of the native joint-test packet follow from: positivity on every joint; the split identity
    with the unrecorded step a hold; and executability with Seeker 313's `possible`. Then the four outcomes are the
    products, as before.
note: Positivity comes with P10's sums, not with additivity alone: the sums make every joint a state, and the exchange
 shows that positivity on pairs alone is weaker. Coarse-graining is two things. The second, that an unrecorded step on
 the first member leaves the second member's corner selection, is typed here from a hold acting through its member;
 that the unrecorded step is a hold is record 234's derived consequence read with the locality packet, and the
 epsilon bill makes the extra record of the first member's outcome local to the first member. The first, that the two
 recorded outcomes add to the unrecorded event, is supplied: it is the identity of one event across a split of the
 other outcome, the premise Seeker 316 leaves open and Builder 551 names a B01 candidate for. So this seat's
 coarse-graining and the Seeker's open premise are one item. Darkness is typed from executability: Seeker 315's two
 blocked controls (executed natively), that a joint outcome's history runs the first member's step, and Seeker 313's
 `possible`; nothing here instantiates the executions in the original world, which is the Seeker's. No count change is
 claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheExchangeOfTheTwoMembersAndTheAntisymmetricJoint
import Theorems.Thm_APFSib_the_joint_tests_are_fixed_natively_positivity_darkness_at_native_pairs_and_the_corner_selection_fix_the_four_outcomes_and_the_met_joint_reads_crossed_two_on_them

set_option autoImplicit false

namespace APFSib.ThePremises

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.NativeTests APFSib.Locality APFSib.NativeJointTests
open scoped Kronecker ComplexOrder

/-- 1. The exchange reads on a pair the size of the members' overlap. -/
theorem the_exchange_reads_on_a_pair_the_size_of_the_overlap (x y : Fin 2 → ℂ) :
    jread (pair x y) exchangeM = (star x ⬝ᵥ y) * star (star x ⬝ᵥ y) := by
  simp [jread, dotProduct, mulVec, exchangeM, Fintype.sum_prod_type, Fin.sum_univ_two, pair]
  ring

/-- 1. So the exchange reads nought or more on every pair. -/
theorem so_the_exchange_reads_nought_or_more_on_every_pair (x y : Fin 2 → ℂ) :
    0 ≤ jread (pair x y) exchangeM := by
  rw [the_exchange_reads_on_a_pair_the_size_of_the_overlap]
  exact mul_star_self_nonneg _

/-- 1. The antisymmetric joint is a sum of two pairs. -/
theorem the_antisymmetric_joint_is_a_sum_of_two_pairs :
    antiJoint = pair (Pi.single 0 1) (Pi.single 1 1) + (-1 : ℂ) • pair (Pi.single 1 1) (Pi.single 0 1) := by
  rw [antiJoint, neg_one_smul, sub_eq_add_neg]

/-- 1. The antisymmetric joint reads the unit as two. -/
theorem the_antisymmetric_joint_reads_the_unit_as_two : jread antiJoint 1 = 2 := by
  simp [antiJoint, jread, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pair]
  norm_num

/-- 1. The antisymmetric joint reads the exchange as minus two. -/
theorem the_antisymmetric_joint_reads_the_exchange_as_minus_two : jread antiJoint exchangeM = -2 := by
  simp [antiJoint, jread, dotProduct, mulVec, exchangeM, Fintype.sum_prod_type, Fin.sum_univ_two, pair]
  norm_num

/-- 1. So a test nonnegative on every pair need not be nonnegative on every joint. -/
theorem so_a_test_nonnegative_on_every_pair_need_not_be_nonnegative_on_every_joint :
    (∀ x y : Fin 2 → ℂ, 0 ≤ jread (pair x y) exchangeM) ∧ ¬ 0 ≤ jread antiJoint exchangeM := by
  refine ⟨so_the_exchange_reads_nought_or_more_on_every_pair, fun h => ?_⟩
  rw [the_antisymmetric_joint_reads_the_exchange_as_minus_two, Complex.nonneg_iff] at h
  norm_num at h

/-- 1. A self-adjoint test nonnegative on every joint is positive. -/
theorem a_self_adjoint_test_nonnegative_on_every_joint_is_positive (E : Matrix J J ℂ) (h1 : E.IsHermitian)
    (h2 : ∀ v : J → ℂ, 0 ≤ jread v E) : E.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr ⟨h1, h2⟩

/-- 2. A hold through the first member leaves the second member's corner selection as it was. -/
theorem a_hold_through_the_first_member_leaves_a_test_of_the_second_as_it_was (A Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : Aᴴ * A = 1) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q) *
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA]

/-- 2. So its readings on every joint are unchanged. -/
theorem so_after_a_hold_through_the_first_member_every_joint_reads_a_test_of_the_second_alike
    (A Q : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1) (v : J → ℂ) :
    jread ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q)
      = jread v ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q) := by
  rw [turning_a_joint_moves_the_reading, a_hold_through_the_first_member_leaves_a_test_of_the_second_as_it_was A Q hA]

/-- 2. An additive step of the first member alone that keeps the unit's reading does too. -/
theorem an_additive_step_of_the_first_member_alone_leaves_every_reading_of_a_test_of_the_second
    (F : (J → ℂ) →+ (J → ℂ)) (A Q : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1)
    (h : ∀ x y : Fin 2 → ℂ, F (pair x y) = pair (A *ᵥ x) y) (v : J → ℂ) :
    jread (F v) ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q) = jread v ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Q) := by
  rw [a_step_of_the_first_member_alone_is_Kronecker_with_the_unit F A h v,
    so_after_a_hold_through_the_first_member_every_joint_reads_a_test_of_the_second_alike A Q hA v]

/-- 2. Coarse-graining from the split identity and the hold. -/
theorem coarse_graining_from_the_split_identity_and_the_hold (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (C : Fin 2 → Matrix J J ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1)
    (hsplit : ∀ b, E 0 b + E 1 b = C b)
    (hhold : ∀ b, C b = (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b) *
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) (b : Fin 2) :
    E 0 b + E 1 b = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b := by
  rw [hsplit, hhold, a_hold_through_the_first_member_leaves_a_test_of_the_second_as_it_was A (Qsel b) hA]

/-- 3. Darkness from what executes. -/
theorem darkness_from_what_executes (E : Matrix J J ℂ) (hE : E.PosSemidef) (Exec : (J → ℂ) → Prop)
    (ExecFirst : (Fin 2 → ℂ) → Prop) (hcomp : ∀ x y, Exec (pair x y) → ExecFirst x)
    (hposs : ∀ v, 0 < (jread v E).re → Exec v) (x : Fin 2 → ℂ) (hblock : ¬ ExecFirst x) (y : Fin 2 → ℂ) :
    jread (pair x y) E = 0 := by
  have hn : 0 ≤ jread (pair x y) E := (posSemidef_iff_dotProduct_mulVec.mp hE).2 _
  rw [Complex.nonneg_iff] at hn
  have hre : (jread (pair x y) E).re = 0 := by
    rcases hn.1.lt_or_eq with h | h
    · exact absurd (hcomp x y (hposs _ h)) hblock
    · exact h.symm
  exact Complex.ext (by rw [hre, Complex.zero_re]) (by rw [Complex.zero_im]; exact hn.2.symm)

/-- 4. So the three premises follow, and the four outcomes are the products. -/
theorem so_the_three_premises_follow_and_the_outcomes_are_the_products (E : Fin 2 → Fin 2 → Matrix J J ℂ)
    (hpos : ∀ a b, (E a b).PosSemidef)
    (C : Fin 2 → Matrix J J ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1)
    (hsplit : ∀ b, E 0 b + E 1 b = C b)
    (hhold : ∀ b, C b = (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Qsel b) *
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (Exec : Fin 2 → Fin 2 → (J → ℂ) → Prop) (ExecFirst : Fin 2 → (Fin 2 → ℂ) → Prop)
    (hcomp : ∀ a b x y, Exec a b (pair x y) → ExecFirst a x)
    (hposs : ∀ a b v, 0 < (jread v (E a b)).re → Exec a b v)
    (hblock : ∀ a, ¬ ExecFirst a (blocked a)) :
    PhaseThenCoordinate E ∧ ∀ a b, E a b = Pout a ⊗ₖ Qsel b := by
  have hP : PhaseThenCoordinate E :=
    ⟨hpos, coarse_graining_from_the_split_identity_and_the_hold E C A hA hsplit hhold,
      fun a b => ⟨darkness_from_what_executes (E a b) (hpos a b) (Exec a b) (ExecFirst a) (hcomp a b)
          (hposs a b) (blocked a) (hblock a) flat,
        darkness_from_what_executes (E a b) (hpos a b) (Exec a b) (ExecFirst a) (hcomp a b)
          (hposs a b) (blocked a) (hblock a) knocked⟩⟩
  exact ⟨hP, phase_then_coordinate_outcomes_are_the_products E hP⟩

end APFSib.ThePremises
