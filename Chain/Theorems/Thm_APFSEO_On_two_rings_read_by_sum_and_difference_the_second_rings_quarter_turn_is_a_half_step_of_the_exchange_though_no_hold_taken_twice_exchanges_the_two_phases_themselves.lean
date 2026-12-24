/-
name: APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
title: On two rings read by sum and difference the second rings quarter turn is a half step of the exchange, though no hold taken twice exchanges the two phases themselves
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. output_structure, no_direct_square: a hold of the outputs changes the rings over and turns each; taken twice it never exchanges the two phases as they stand.
 2. reader_unique, endpoints, linear_readout: the reading by half the sum and half the difference is the one linear reading that sends alike to the one channel and opposed to the other; every hold is linear on it.
 3. second_is_halfFlip, second_twice, invert_is_crossing: the second ring's quarter turn is a half step, and one hold is the crossing.
 4. balanced_and_interfering, three_readings, second_interferes: any hold that exchanges the channels in two is half and half at the middle, and the crossing there changes the end.
 5. time_family_supplies_half: a family of linear steps that add up in time would supply a half step.
note: Two rings of one system. The source file is the one of the later study, which is the same as the first study's but for its imports and one definition. An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole
import Theorems.Thm_APFSEO_If_one_linear_step_taken_twice_exchanges_two_channels_with_a_sign_or_none_each_channel_goes_half_and_half_at_the_middle_and_a_crossing_put_in_there_changes_the_end
import Theorems.Thm_APFSEO_Four_preparations_told_apart_by_four_tests_in_equal_and_separate_scores_need_at_least_four_records_whatever_real_table_stands_between
import Definitions.Def_APFSEO_TheTwoChannelsOfTheStripAndALinearStepThatTakenTwiceIsTheExchange
import Definitions.Def_APFSEO_FourTestsThatScoreFourPreparationsApart

set_option autoImplicit false

namespace TwoRingStudy

open APFSib.MobiusOccupant.ContextHoldReach

open APFOccupant.StripForm MobiusStudy Complex

theorem mono_output (σ : Equiv.Perm (Fin 2)) (b c : Fin 2 → Bool) :
    OutputForm (mono σ b c) := by
  obtain ⟨π,s,h⟩ := mono_is_rearr σ b c
  exact ⟨⟨π,s,(funext h).symm⟩, mono_respects σ b c⟩

/-- This is the phase action already implicit in the raw Boolean equations. -/
theorem phase_rule (σ : Equiv.Perm (Fin 2)) (b c : Fin 2 → Bool) (o : Raw) (j : Fin 2) :
    phases (mono σ b c o) j = unitOf (b j) (c j) * phases o (σ j) := by
  simp only [phases, mono, Bool.false_xor, Bool.true_xor, Bool.false_and,
    Bool.true_and, Bool.xor_false]
  cases hb : b j <;> cases hc : c j <;> cases hx : o (σ j, false) <;>
    cases hy : o (σ j, true) <;> simp [ph, unitOf, hx, hy]

theorem output_structure {F : Raw → Raw} (h : OutputForm F) :
    ∃ (σ : Equiv.Perm (Fin 2)) (u : Fin 2 → ℂ),
      ∀ o j, phases (F o) j = u j * phases o (σ j) := by
  obtain ⟨⟨π,s,rfl⟩,hr⟩ := h
  obtain ⟨σ,b,c,e⟩ := (respects_iff π s).mp hr
  exact ⟨σ,fun j => unitOf (b j) (c j),fun o j => by rw [e]; exact phase_rule σ b c o j⟩

theorem same_phases : direct same = (1,1) := rfl

theorem opposite_phases : direct opposite = (1,-1) := rfl

private theorem twice_index (σ : Equiv.Perm (Fin 2)) : σ (σ 0) = 0 := by
  by_cases e : σ 0 = 0
  · rw [e,e]
  have h : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have h₁ : σ 0 = 1 := by omega
  rw [h₁]
  omega

/-- If the two output phases themselves are the channels, the first component
    after two applications only depends on the first initial component.
    The two endpoint probes therefore already exclude a full flip. -/
theorem no_direct_square {F : Raw → Raw} (h : OutputForm F) (s : ℂ) (hs : s ≠ 0) :
    ¬ ∀ o, direct (F (F o)) = MobiusStudy.exchange s (direct o) := by
  intro hsq
  obtain ⟨σ,u,act⟩ := output_structure h
  have keep (o : Raw) : (direct (F (F o))).1 = u 0 * (u (σ 0) * (direct o).1) := by
    change phases (F (F o)) 0 = u 0 * (u (σ 0) * phases o 0)
    rw [act, act, twice_index]
  have e : (direct (F (F same))).1 = (direct (F (F opposite))).1 := by
    rw [keep, keep, same_phases, opposite_phases]
  rw [hsq, hsq, same_phases, opposite_phases] at e
  simp only [MobiusStudy.exchange, mul_one, mul_neg] at e
  apply hs
  linear_combination (1/2 : ℂ) * e

theorem decode_encode (v : Ket) : decode (encode v) = v := by
  apply Prod.ext <;> simp [decode, encode]

theorem encode_decode (v : Ket) : encode (decode v) = v := by
  apply Prod.ext <;> simp [decode, encode] <;> ring

theorem endpoints : readPair same = ket0 ∧ readPair opposite = ket1 := by
  change decode (direct same) = ket0 ∧ decode (direct opposite) = ket1
  rw [same_phases, opposite_phases]
  constructor <;> apply Prod.ext <;> simp [decode, ket0, ket1]

/-- A complex-linear map is fixed by the two reference tests. -/
theorem expand (L : Op) (v : Ket) :
    L v = v.1 • L ket0 + v.2 • L ket1 := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp [ket0, ket1]

theorem references_determine {A B : Op} (h₀ : A ket0 = B ket0) (h₁ : A ket1 = B ket1) :
    A = B := by
  apply LinearMap.ext
  intro v
  rw [expand A v, expand B v, h₀, h₁]

/-- The sole linear reader taking the in-phase pair to 0 and the opposite
    pair to 1 is the calibrated sum/difference reader. -/
theorem reader_unique (L : Op) (a : L (direct same) = ket0)
    (b : L (direct opposite) = ket1) : L = decode := by
  have de : L.comp encode = LinearMap.id := by
    apply references_determine
    · change L (encode ket0) = ket0
      rw [show encode ket0 = direct same by simp [encode,ket0,same_phases]]
      exact a
    · change L (encode ket1) = ket1
      rw [show encode ket1 = direct opposite by simp [encode,ket1,opposite_phases]]
      exact b
  apply LinearMap.ext
  intro v
  have d := LinearMap.congr_fun de (decode v)
  change L (encode (decode v)) = decode v at d
  rwa [encode_decode] at d

theorem slot_direct (o : Raw) (j : Fin 2) : slot j (direct o) = phases o j := by
  fin_cases j <;> rfl

/-- Linearity on the decoded image is obtained from the output rule.
    It is not passed in as a hypothesis about F. -/
theorem linear_readout {F : Raw → Raw} (h : OutputForm F) :
    ∃ Uo : Op, ∀ o : Raw, Uo (readPair o) = readPair (F o) := by
  obtain ⟨σ,u,act⟩ := output_structure h
  refine ⟨decode.comp ((rawMap σ u).comp encode), ?_⟩
  intro o
  change decode (rawMap σ u (encode (decode (direct o)))) = decode (direct (F o))
  rw [encode_decode]
  apply congrArg decode
  change (u 0 * slot (σ 0) (direct o), u 1 * slot (σ 1) (direct o)) =
    (phases (F o) 0, phases (F o) 1)
  rw [slot_direct, slot_direct, act, act]

theorem unique_readout {F : Raw → Raw} {A B : Op}
    (h : ∀ o, A (readPair o) = readPair (F o))
    (g : ∀ o, B (readPair o) = readPair (F o)) : A = B := by
  apply references_determine
  · rw [← endpoints.1, h, g]
  · rw [← endpoints.2, h, g]

theorem square_from_tests {F : Raw → Raw} {Uo : Op}
    (acts : ∀ o, Uo (readPair o) = readPair (F o))
    (tests : SwapsTwice F) : Half 1 Uo := by
  have h₀ : Uo (Uo ket0) = ket1 := by rw [← endpoints.1, acts, acts, tests.1]
  have h₁ : Uo (Uo ket1) = ket0 := by rw [← endpoints.2, acts, acts, tests.2]
  intro v
  rw [expand Uo v, map_add, map_smul, map_smul, h₀, h₁]
  simp [ket0, ket1, MobiusStudy.exchange]

theorem second_ok : OutputForm second := mono_output _ _ _

theorem invert_ok : OutputForm invert := mono_output _ _ _

theorem second_on_phases (o : Raw) :
    direct (second o) = ((direct o).1, I * (direct o).2) := by
  unfold direct second
  rw [phase_rule, phase_rule]
  change ((1 : ℂ) * phases o 0, I * phases o 1) = _
  rw [one_mul]

theorem invert_on_phases (o : Raw) :
    direct (invert o) = (-(direct o).2, -(direct o).1) := by
  unfold direct invert
  rw [phase_rule, phase_rule, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp [unitOf]

theorem second_is_halfFlip (o : Raw) :
    halfFlip (readPair o) = readPair (second o) := by
  unfold readPair
  rw [second_on_phases]
  apply Prod.ext <;> simp [halfFlip, mix, decode] <;> ring

theorem invert_is_crossing (o : Raw) :
    readPair (invert o) = crossOne (readPair o) := by
  unfold readPair
  rw [invert_on_phases]
  apply Prod.ext <;> simp [crossOne, decode] <;> ring

theorem second_twice (o : Raw) :
    readPair (second (second o)) = reenter (readPair o) := by
  rw [← second_is_halfFlip, ← second_is_halfFlip, halfFlip_on_strip]

theorem second_passes : SwapsTwice second := by
  unfold SwapsTwice
  rw [second_twice, second_twice, endpoints.1, endpoints.2]
  exact ⟨rfl,rfl⟩

/-- A control: even the identity has the two output properties. -/
theorem identity_control : OutputForm id ∧ ¬ SwapsTwice id := by
  constructor
  · refine ⟨⟨1,fun _ => false,?_⟩,fun _ => rfl⟩
    funext o p
    simp [rearr]
  · intro h
    have bad : ket0 = ket1 := endpoints.1.symm.trans h.1
    have := congrArg Prod.fst bad
    simp [ket0, ket1] at this

/-- An actual midpoint statement about all such raw maps, with no external
    linear operator assumed. The crossing is an explicit second raw move. -/
theorem balanced_and_interfering {F : Raw → Raw}
    (form : OutputForm F) (tests : SwapsTwice F) :
    Balanced (readPair (F same)) ∧ Balanced (readPair (F opposite)) ∧
    Balanced (readPair (invert (F same))) ∧
    readPair (F (F same)) = ket1 ∧
    (∃ c : ℂ, normSq c = 1 ∧ readPair (F (invert (F same))) = c • ket0) := by
  obtain ⟨Uo,act⟩ := linear_readout form
  have h := square_from_tests act tests
  have hh := forced_balance (map_one _) h
  obtain ⟨h₀,hc,h₁, c, hn, he⟩ := interference (map_one _) h
  have a : readPair (F same) = Uo ket0 := by rw [← act, endpoints.1]
  have b : readPair (F opposite) = Uo ket1 := by rw [← act, endpoints.2]
  refine ⟨a.symm ▸ h₀, b.symm ▸ hh.2, ?_, tests.1, c, hn, ?_⟩
  · rw [invert_is_crossing, a]
    exact hc
  · rw [← act, invert_is_crossing, a]
    exact he

/-- The concrete interference test for the second-ring knock. -/
theorem three_readings :
    direct same = (1,1) ∧ direct (second same) = (1,I) ∧
    direct (second (second same)) = (1,-1) ∧
    direct (second (invert (second same))) = (-I,-I) := by
  simp only [second_on_phases, invert_on_phases, same_phases]
  simp

theorem second_interferes :
    readPair (second same) = ((1+I)/2, (1-I)/2) ∧
    readPair (second (second same)) = ket1 ∧
    readPair (second (invert (second same))) = (-I) • ket0 := by
  refine ⟨?_,second_passes.1,?_⟩
  · rw [readPair,three_readings.2.1]
    rfl
  · rw [readPair,three_readings.2.2.2]
    apply Prod.ext <;> simp [decode,ket0]

theorem second_inverse (o : Raw) : second (second (second (second o))) = o := by
  funext p
  obtain ⟨j,x⟩ := p
  fin_cases j <;> cases x <;> simp [second,mono]

theorem invert_inverse (o : Raw) : invert (invert o) = o := by
  funext p
  obtain ⟨j,x⟩ := p
  fin_cases j <;> cases x <;> simp [invert,mono]

/-- Any physical interpretation of a single step that simply repeats the same
    additive-time action would supply a square root. No continuity is needed
    for this implication, only the common time law and this exact endpoint. -/
theorem time_family_supplies_half (T : ℝ → Op)
    (combine : ∀ a b v, T (a+b) v = T a (T b v))
    (at_one : ∀ v, T 1 v = reenter v) : Half 1 (T (1/2)) := by
  intro v
  rw [← combine]
  norm_num
  rw [at_one, unsigned]

end TwoRingStudy
