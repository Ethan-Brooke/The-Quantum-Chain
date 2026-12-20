/-
APF Foundation Ledger — private research, Sib
name: APFSib_like_members_a_step_turning_both_is_minus_one_on_every_joint_beside_its_turned_copy_a_joint_leaves_nothing_and_the_predictor_sees_the_sign_only_beside
title: Like members: a step turning both is minus one on every joint; beside its turned copy a joint leaves nothing; the predictor sees the sign only beside
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 12:33): "Yes let's add that - and make sure it's captured by the predictor also".
 Record 235 (way C). The sums-of-pairs packet (Closet 50240d3), this seat's locality packet (Closet 7a8b0ae), the
 predictor on file (`APFSib.Predictor`, 18 December) and its bridge to B01 on file (`APFSib.Profiles`, 19 December).
status: theorems on supplied definitions, on the predictor on file and on the two packets named.
statement:
 1. On a pair, a quarter turn of both members is a half turn of the pair. On the other sheet it changes nothing.
 2. Every joint is a sum of four pairs of the other sheet too.
 3. An additive step that turns both members on every pair is minus one on every joint, the entangled ones too.
    On the other sheet such a step is the unit on every joint.
 4. So a joint beside its copy with both members turned leaves nothing. On the other sheet it is twice the joint.
 5. In the machine of joints (additive steps, the K2 reading of every joint test), a run of steps takes a joint's
    half turn to the half turn of the run, and a joint and its half turn have one future.
 6. So the predictor does not see a quarter turn of both members: on every causal state the step is the unit, on
    either sheet.
 7. But beside its turned copy it tells the sheets apart: for a joint that reads the unit as one, the joint beside
    its turned copy has the future of nought on the first sheet and not on the other.
 8. Through the 19 December bridge (causal states are B01's physical states of the word-and-reading profile): a
    joint and its half turn are one physical state of B01, and beside its turned copy B01's physical states tell
    the sheets apart.
 9. On the other sheet, turning the first member is the half turn of turning the second. So on either sheet the
    predictor forgets which member turned: Sib 612's R2 holds on both sheets and cannot choose between them.
note: Record 235's half turn is not read on one joint. Every reading after every run of additive steps is the same
 for a joint and its half turn, so the two are one causal state and, by the 19 December bridge, one physical
 state of B01 for this word-and-reading profile (statement 8). What separates like members (record 235) from a member with its
 opposite (Seeker 311's store) is the joint beside its turned copy: nothing in the first, twice the joint in the
 second. That is Sib 546's wording, "a joint beside itself with both members knocked once leaves nothing", and it
 is the form in which the predictor sees record 235. Additivity of steps is assumed, as in the locality packet;
 the first knock acting as i is built into the pairs. No count change is claimed. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_AStepThatTurnsBothMembersOnEachSheetAndTheMachineOfJointsWithItsStepsAndTests
import Theorems.Thm_APFSib_the_predictors_causal_states_are_B01s_physical_states_for_the_word_and_reading_profile_and_on_finitely_many_an_operation_merges_none_exactly_when_it_is_reversible_on_profiles
import Theorems.Thm_APFSib_on_sums_of_pairs_steps_and_tests_that_act_on_pairs_member_by_member_are_Kronecker_so_the_fourteen_fifths_scores_need_no_further_input_and_real_members_would_not_fix_the_test

set_option autoImplicit false

namespace APFSib.LikeMembers

open Matrix Complex APFSib.SumsOfPairs APFSib.Locality APFSib.Predictor

/-- 1. On a pair, a quarter turn of both members is a half turn of the pair. -/
theorem on_a_pair_a_quarter_turn_of_both_members_is_a_half_turn (x y : Fin 2 → ℂ) :
    pair (I • x) (I • y) = -pair x y := by
  funext p
  simp only [pair, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  linear_combination (x p.1 * y p.2) * Complex.I_sq

/-- 1. On the other sheet a quarter turn of both members changes nothing. -/
theorem on_the_other_sheet_a_quarter_turn_of_both_members_changes_no_pair (x y : Fin 2 → ℂ) :
    pairC (I • x) (I • y) = pairC x y := by
  funext p
  have hI : (star I : ℂ) = -I := Complex.conj_I
  simp only [pairC, Pi.smul_apply, smul_eq_mul, star_mul', hI]
  linear_combination (-(x p.1 * star (y p.2))) * Complex.I_sq

/-- 2. Every joint is a sum of four pairs of the other sheet. -/
theorem every_joint_is_a_sum_of_four_other_sheet_pairs (v : J → ℂ) :
    v = ∑ p : J, pairC (v p • Pi.single p.1 1) (Pi.single p.2 1) := by
  have hs : ∀ j : Fin 2, star (Pi.single j (1 : ℂ) : Fin 2 → ℂ) = Pi.single j 1 := by
    intro j; funext k; by_cases hk : k = j <;> simp [hk]
  have e : ∀ p : J, pairC (v p • Pi.single p.1 1) (Pi.single p.2 1)
      = pair (v p • Pi.single p.1 1) (Pi.single p.2 1) := by
    intro p
    show pair _ (star (Pi.single p.2 (1 : ℂ))) = _
    rw [hs]
  simp only [e]
  exact every_joint_is_a_sum_of_four_pairs v

/-- 3. A step that turns both members on every pair is minus one on every joint. -/
theorem a_step_turning_both_members_is_minus_one_on_every_joint (F : (J → ℂ) →+ (J → ℂ))
    (h : TurnsBothOnPairs F) (v : J → ℂ) : F v = -v := by
  have e := every_joint_is_a_sum_of_four_pairs v
  calc F v = F (∑ p : J, pair (v p • Pi.single p.1 1) (Pi.single p.2 1)) := by rw [← e]
    _ = ∑ p : J, -pair (v p • Pi.single p.1 1) (Pi.single p.2 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h, on_a_pair_a_quarter_turn_of_both_members_is_a_half_turn]
    _ = -v := by rw [Finset.sum_neg_distrib, ← e]

/-- 3. On the other sheet a step that turns both members on every pair is the unit on every joint. -/
theorem on_the_other_sheet_a_step_turning_both_members_changes_no_joint (G : (J → ℂ) →+ (J → ℂ))
    (h : TurnsBothOnOtherSheetPairs G) (v : J → ℂ) : G v = v := by
  have e := every_joint_is_a_sum_of_four_other_sheet_pairs v
  calc G v = G (∑ p : J, pairC (v p • Pi.single p.1 1) (Pi.single p.2 1)) := by rw [← e]
    _ = ∑ p : J, pairC (v p • Pi.single p.1 1) (Pi.single p.2 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h, on_the_other_sheet_a_quarter_turn_of_both_members_changes_no_pair]
    _ = v := e.symm

/-- 4. A joint beside its copy with both members turned leaves nothing. -/
theorem a_joint_beside_its_turned_copy_leaves_nothing (F : (J → ℂ) →+ (J → ℂ)) (h : TurnsBothOnPairs F)
    (v : J → ℂ) : v + F v = 0 := by
  rw [a_step_turning_both_members_is_minus_one_on_every_joint F h v, add_neg_cancel]

/-- 4. On the other sheet a joint beside its turned copy is twice the joint. -/
theorem on_the_other_sheet_a_joint_beside_its_turned_copy_is_twice_the_joint (G : (J → ℂ) →+ (J → ℂ))
    (h : TurnsBothOnOtherSheetPairs G) (v : J → ℂ) : v + G v = (2 : ℂ) • v := by
  rw [on_the_other_sheet_a_step_turning_both_members_changes_no_joint G h v, two_smul]

/-- 5. A joint and its half turn read every joint test alike. -/
theorem a_joint_and_its_half_turn_read_alike (v : J → ℂ) (M : Matrix J J ℂ) : jread (-v) M = jread v M := by
  simp [jread, Matrix.mulVec_neg]

/-- 5. A run of steps takes a joint's half turn to the half turn of the run. -/
theorem a_run_of_steps_takes_a_half_turn_to_the_half_turn_of_the_run (w : List ((J → ℂ) →+ (J → ℂ))) :
    ∀ v : J → ℂ, run jointStep w (-v) = -(run jointStep w v) := by
  induction w with
  | nil => intro v; rfl
  | cons a w ih =>
    intro v
    simp only [run, jointStep, map_neg]
    exact ih (a v)

/-- 5. A joint and its half turn have one future. -/
theorem a_joint_and_its_half_turn_have_one_future (v : J → ℂ) :
    SameFuture jointStep jointRead v (-v) := by
  intro w
  rw [a_run_of_steps_takes_a_half_turn_to_the_half_turn_of_the_run]
  funext M
  simp only [jointRead]
  rw [a_joint_and_its_half_turn_read_alike]

/-- 6. The predictor does not see a quarter turn of both members: on every causal state it is the unit. -/
theorem so_the_predictor_does_not_see_a_quarter_turn_of_both_members (F : (J → ℂ) →+ (J → ℂ))
    (h : TurnsBothOnPairs F) (q : CausalState jointStep jointRead) :
    causalStep jointStep jointRead F q = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hv : SameFuture jointStep jointRead (jointStep F v) v := by
      rw [show jointStep F v = -v from a_step_turning_both_members_is_minus_one_on_every_joint F h v]
      exact fun w => (a_joint_and_its_half_turn_have_one_future v w).symm
    exact Quotient.sound (s := futureSetoid jointStep jointRead) hv

/-- 6. On the other sheet too the predictor does not see it. -/
theorem on_the_other_sheet_too_the_predictor_does_not_see_a_quarter_turn_of_both_members
    (G : (J → ℂ) →+ (J → ℂ)) (h : TurnsBothOnOtherSheetPairs G) (q : CausalState jointStep jointRead) :
    causalStep jointStep jointRead G q = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hv : SameFuture jointStep jointRead (jointStep G v) v := by
      rw [show jointStep G v = v from on_the_other_sheet_a_step_turning_both_members_changes_no_joint G h v]
      exact fun w => rfl
    exact Quotient.sound (s := futureSetoid jointStep jointRead) hv

/-- 7. Twice a joint reads four times. -/
theorem twice_a_joint_reads_four_times (v : J → ℂ) (M : Matrix J J ℂ) :
    jread ((2 : ℂ) • v) M = 4 * jread v M := by
  rw [two_smul]
  simp only [jread, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add]
  ring

/-- 7. But beside its turned copy the predictor tells the sheets apart. -/
theorem but_beside_its_turned_copy_the_predictor_tells_the_sheets_apart (F G : (J → ℂ) →+ (J → ℂ))
    (hF : TurnsBothOnPairs F) (hG : TurnsBothOnOtherSheetPairs G) (v : J → ℂ) (hv : jread v 1 = 1) :
    SameFuture jointStep jointRead (v + F v) 0 ∧ ¬ SameFuture jointStep jointRead (v + G v) 0 := by
  refine ⟨?_, fun H => ?_⟩
  · rw [a_joint_beside_its_turned_copy_leaves_nothing F hF v]
    exact fun w => rfl
  · rw [on_the_other_sheet_a_joint_beside_its_turned_copy_is_twice_the_joint G hG v] at H
    have h0 := congrFun (H []) (1 : Matrix J J ℂ)
    simp only [run, jointRead, twice_a_joint_reads_four_times, hv] at h0
    simp [jread] at h0

/-- 8. So a joint and its half turn are one physical state of B01, for the word-and-reading profile of the machine
of joints. -/
theorem so_a_joint_and_its_half_turn_are_one_physical_state_of_B01 (v : J → ℂ) :
    APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) v
      = APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) (-v) :=
  Quot.sound ((APFSib.Profiles.one_future_exactly_when_one_profile jointStep jointRead v (-v)).mp
    (a_joint_and_its_half_turn_have_one_future v))

/-- 8. And beside its turned copy, B01's physical states tell the sheets apart. -/
theorem and_beside_its_turned_copy_B01s_physical_states_tell_the_sheets_apart (F G : (J → ℂ) →+ (J → ℂ))
    (hF : TurnsBothOnPairs F) (hG : TurnsBothOnOtherSheetPairs G) (v : J → ℂ) (hv : jread v 1 = 1) :
    APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) (v + F v)
        = APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) 0 ∧
      APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) (v + G v)
        ≠ APFB01.physicalClass (APFSib.Profiles.futureProfile jointStep jointRead) 0 := by
  refine ⟨by rw [a_joint_beside_its_turned_copy_leaves_nothing F hF v], fun e0 => ?_⟩
  obtain ⟨e, he⟩ := APFSib.Profiles.the_causal_states_are_the_physical_states_of_the_profile jointStep jointRead
  rw [← he, ← he] at e0
  exact (but_beside_its_turned_copy_the_predictor_tells_the_sheets_apart F G hF hG v hv).2
    (Quotient.exact (e.injective e0))

/-- 9. On the other sheet, turning the first member is the half turn of turning the second. -/
theorem on_the_other_sheet_turning_the_first_member_is_the_half_turn_of_turning_the_second (x y : Fin 2 → ℂ) :
    pairC (I • x) y = -pairC x (I • y) := by
  obtain ⟨h1, h2⟩ := the_other_sheet_turns_the_two_members_opposite_ways x y
  rw [h1, h2, neg_neg]

/-- 9. So on either sheet the predictor forgets which member turned. -/
theorem so_on_either_sheet_the_predictor_forgets_which_member_turned (x y : Fin 2 → ℂ) :
    SameFuture jointStep jointRead (pair (I • x) y) (pair x (I • y)) ∧
      SameFuture jointStep jointRead (pairC (I • x) y) (pairC x (I • y)) := by
  refine ⟨?_, ?_⟩
  · rw [a_pair_shares_the_quarter_turn]
    exact fun w => rfl
  · rw [on_the_other_sheet_turning_the_first_member_is_the_half_turn_of_turning_the_second]
    exact fun w => (a_joint_and_its_half_turn_have_one_future (pairC x (I • y)) w).symm

end APFSib.LikeMembers
