/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_on_any_space_meeting_the_carrier_checklist_a_joiner_of_the_two_components_mixed_by_counts_that_comes_back_in_four_is_done_twice_the_reverse_up_to_size
title: On any space of held states that meets K3's carrier checklist, a joiner of the two components mixed with doing nothing by counts, if it comes back in four, is done twice the reverse up to size
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 09:28 Pacific: "Yes", to this seat's question of
 about 09:24: whether to fold the typing of "nothing more at one mark" into the building of Paper 10 beside the
 tree, along with step 1 of 09:16 (restate pass 355 on any space meeting K3's checklist). A direction; not a
 ruling. Def_APFPaper5_K3_CarrierFrame (13 November) for the checklist; Thm_APFPaper5_K3_carrier_representation
 (13 November) for frame_gram, frameMap_injective and pullback_spec. Pass 355
 (Thm_APFPaper6_the_joining_numbers_are_counts_of_ways_..., 4 December) for the same result on two-by-two
 complex tables, which this file restates on the carrier. Rulings used there, as recorded: 19 November 09:43
 HST, where ways meet what is counted is the ways one at a time and two at a time; 20 November 13:10 HST,
 numbers add where ways meet; 20 November 21:31 and 18:10 HST, the joining turn is a hold and a hold comes
 back; 19 November 05:17 HST, once fully round is the reverse where two ways meet.
status: Theorems on every space V of held states that meets IsTwoComponentCarrier B J a b. Taken as hypotheses:
 the knock of the side S, given by what it does to the two unit states (S a = b, S b = -a), additive,
 homogeneous and going with the common quarter turn J; the joiner T, additive, homogeneous, going with J,
 turning S round, and not nought; the mix c v + s T v with plain numbers c and s, neither nought, and that it
 taken four times is a two-part number m1 + m2 J times doing nothing. The reading that a way's number is two
 arms is here literally K3's checklist (assumption 3 of pass 354). That an interface's held states meet the
 checklist is NOT shown: that is the carrier gap. Nothing is derived from the six inputs.
statement: in words.
 1. On the carrier, a map that is additive, homogeneous and goes with the common quarter turn is fixed by
    where it sends the two unit states a and b.
 2. The knock of the side done twice is the reverse.
 3. Read in values and rates, the knock of the side is K3's own recombination by the unit pair (0, 1).
 4. The joiner done twice is one two-part number times doing nothing: T (T v) = alpha v + beta J v.
 5. If the joiner is not nought, no two-part number times it is a two-part number times doing nothing unless
    both are nought.
 6. Where ways meet, each going straight or carried across, the joining at v is the number of straight ways
    times v plus the number of carried ways times T v: its two numbers are counts.
 7. The main theorem: if the mix with plain counts c and s, neither nought, taken four times, is m1 + m2 J
    times doing nothing, then the joiner done twice is the reverse times c squared over s squared, which is
    above nought, m1 is minus four c to the fourth, and m2 is nought.
 8. A witness: on four real coordinates, the joiner that turns the first arm a quarter forward and the second a
    quarter back meets every hypothesis, and with counts one and one comes back in four as minus four.
 9. A control: the joiner D that leaves the first arm and reverses the second meets every hypothesis on T
    except that done twice it is doing nothing, so no mix of it by plain counts comes back in four; while the
    common quarter turn after D is the joiner of 8.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K3_CarrierFrame
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFPaper5.K3.JoinerOnTheCarrier

open APFPaper5.K1 APFPaper5.K3

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- 1. A map that is additive, homogeneous and goes with the common quarter turn is fixed by where it sends
the two unit states. -/
theorem a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states (J : V → V) (a b : V)
    (F : V → V) (hFadd : ∀ x y : V, F (x + y) = F x + F y) (hFsmul : ∀ (r : ℝ) (x : V), F (r • x) = r • F x)
    (hFJ : ∀ x : V, F (J x) = J (F x)) (x y z w : ℝ) :
    F (x • a + y • J a + z • b + w • J b) = x • F a + y • J (F a) + z • F b + w • J (F b) := by
  rw [hFadd, hFadd, hFadd, hFsmul, hFsmul, hFsmul, hFsmul, hFJ, hFJ]

/-- The common quarter turn on a combination of the four frame states. -/
theorem the_common_knock_on_the_frame (B : V → V → ℝ) (J : V → V) (a b : V)
    (hc : IsTwoComponentCarrier B J a b) (x y z w : ℝ) :
    J (x • a + y • J a + z • b + w • J b) = x • J a + (-y) • a + z • J b + (-w) • b := by
  obtain ⟨_, _, hJadd, hJsmul, hJsq, _⟩ := hc
  rw [hJadd, hJadd, hJadd, hJsmul, hJsmul, hJsmul, hJsmul, hJsq, hJsq]
  module

/-- 2. The knock of the side done twice is the reverse. -/
theorem the_knock_of_the_side_done_twice_is_the_reverse (B : V → V → ℝ) (J : V → V) (a b : V)
    (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (v : V) :
    S (S v) = -v := by
  obtain ⟨x, y, z, w, hv⟩ := hc.2.2.2.2.2.2.2.2.2.2 v
  have hJsmul := hc.2.2.2.1
  have hS2add : ∀ p q : V, S (S (p + q)) = S (S p) + S (S q) := fun p q => by rw [hSadd, hSadd]
  have hS2smul : ∀ (r : ℝ) (p : V), S (S (r • p)) = r • S (S p) := fun r p => by rw [hSsmul, hSsmul]
  have hS2J : ∀ p : V, S (S (J p)) = J (S (S p)) := fun p => by rw [hSJ, hSJ]
  rw [hv, a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states J a b
    (fun p => S (S p)) hS2add hS2smul hS2J]
  have hJneg : ∀ p : V, J (-p) = -J p := fun p => by
    have e := hJsmul (-1) p
    simpa using e
  have hSneg : ∀ p : V, S (-p) = -S p := fun p => by
    have e := hSsmul (-1) p
    simpa using e
  simp only [hSa, hSb, hSneg, hJneg]
  module

/-- 3. Read in values and rates, the knock of the side is K3's recombination by the unit pair (0, 1). -/
theorem read_in_values_and_rates_the_knock_of_the_side_is_the_recombination_by_nought_and_one
    (B : V → V → ℝ) (J : V → V) (a b : V) (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (h : Held2) :
    pullback B J a b S h = mix 0 1 h := by
  apply frameMap_injective B J a b hc
  rw [pullback_spec B J a b hc]
  have hJsmul := hc.2.2.2.1
  have hJneg : J (-a) = -J a := by
    have e := hJsmul (-1) a
    simpa using e
  dsimp only [frameMap, mix]
  rw [a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states J a b S hSadd hSsmul hSJ,
    hSa, hSb, hJneg]
  module

/-- 4. The joiner done twice is one two-part number times doing nothing. -/
theorem the_joiner_done_twice_is_one_two_part_number_times_doing_nothing
    (B : V → V → ℝ) (J : V → V) (a b : V) (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (T : V → V)
    (hTadd : ∀ x y : V, T (x + y) = T x + T y) (hTsmul : ∀ (r : ℝ) (x : V), T (r • x) = r • T x)
    (hTJ : ∀ x : V, T (J x) = J (T x)) (hTS : ∀ x : V, T (S x) = -(S (T x))) :
    ∃ α β : ℝ, ∀ v : V, T (T v) = α • v + β • J v := by
  have hJsmul := hc.2.2.2.1
  have hJneg : ∀ p : V, J (-p) = -J p := fun p => by
    have e := hJsmul (-1) p
    simpa using e
  have hTneg : ∀ p : V, T (-p) = -T p := fun p => by
    have e := hTsmul (-1) p
    simpa using e
  have hJF := the_common_knock_on_the_frame B J a b hc
  have hSF := a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states J a b S hSadd hSsmul hSJ
  have hTF := a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states J a b T hTadd hTsmul hTJ
  obtain ⟨p1, p2, q1, q2, hu⟩ := hc.2.2.2.2.2.2.2.2.2.2 (T a)
  -- where the knock of the side sends the joiner's image of a
  have hSu : S (T a) = (-q1) • a + (-q2) • J a + p1 • b + p2 • J b := by
    rw [hu, hSF, hSa, hSb, hJneg]
    module
  have hTb : T b = -S (T a) := by rw [← hSa, hTS]
  -- the joiner done twice, on a
  have hTTa : T (T a) = (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • a + (2 * (p1 * p2 + q1 * q2)) • J a := by
    rw [hu, hTF, hTb, hJneg, hSu, hu, hJF, hJF]
    module
  -- the joiner done twice, on b
  have hTTb : T (T b) = (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • b + (2 * (p1 * p2 + q1 * q2)) • J b := by
    have e : T (T b) = S (T (T a)) := by
      rw [hTb, hTneg, hTS, neg_neg]
    rw [e, hTTa, hSadd, hSsmul, hSsmul, hSJ, hSa]
  refine ⟨p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2, 2 * (p1 * p2 + q1 * q2), ?_⟩
  intro v
  obtain ⟨x, y, z, w, hv⟩ := hc.2.2.2.2.2.2.2.2.2.2 v
  have hT2add : ∀ p q : V, T (T (p + q)) = T (T p) + T (T q) := fun p q => by rw [hTadd, hTadd]
  have hT2smul : ∀ (r : ℝ) (p : V), T (T (r • p)) = r • T (T p) := fun r p => by rw [hTsmul, hTsmul]
  have hT2J : ∀ p : V, T (T (J p)) = J (T (T p)) := fun p => by rw [hTJ, hTJ]
  rw [hv, a_map_that_goes_with_the_common_knock_is_fixed_by_the_two_unit_states J a b (fun p => T (T p))
    hT2add hT2smul hT2J]
  rw [hTTa, hTTb, hJF]
  have hJa : J ((p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • a + (2 * (p1 * p2 + q1 * q2)) • J a) =
      (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • J a + (-(2 * (p1 * p2 + q1 * q2))) • a := by
    have e' : (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • a + (2 * (p1 * p2 + q1 * q2)) • J a =
        (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • a + (2 * (p1 * p2 + q1 * q2)) • J a + (0 : ℝ) • b +
          (0 : ℝ) • J b := by module
    rw [e', hJF]
    module
  have hJb : J ((p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • b + (2 * (p1 * p2 + q1 * q2)) • J b) =
      (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • J b + (-(2 * (p1 * p2 + q1 * q2))) • b := by
    have e' : (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • b + (2 * (p1 * p2 + q1 * q2)) • J b =
        (0 : ℝ) • a + (0 : ℝ) • J a + (p1 * p1 - p2 * p2 + q1 * q1 - q2 * q2) • b +
          (2 * (p1 * p2 + q1 * q2)) • J b := by module
    rw [e', hJF]
    module
  rw [hJa, hJb]
  module

/-- 5. If the joiner is not nought, a two-part number times it is a two-part number times doing nothing only
when both are nought. -/
theorem if_the_joiner_is_not_nought_it_is_no_mix_of_doing_nothing
    (B : V → V → ℝ) (J : V → V) (a b : V) (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (T : V → V)
    (hTS : ∀ x : V, T (S x) = -(S (T x))) (hT0 : ∃ v : V, T v ≠ 0) (x y z w : ℝ)
    (h : ∀ v : V, x • T v + y • J (T v) = z • v + w • J v) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have g := frame_gram B J a b hc
  have hS2 := the_knock_of_the_side_done_twice_is_the_reverse B J a b hc S hSadd hSsmul hSJ hSa hSb
  obtain ⟨⟨_, _, hB3, hB4⟩, _, hJadd, hJsmul, hJsq, _, haa, _, _, _, _⟩ := hc
  -- the part that is a two-part number times doing nothing vanishes
  have hzw : ∀ v : V, z • v + w • J v = 0 := by
    intro v
    have e1 := h (S v)
    rw [hTS] at e1
    have e2 : S (z • v + w • J v) = z • S v + w • J (S v) := by
      rw [hSadd, hSsmul, hSsmul, hSJ]
    have e3 : S (x • T v + y • J (T v)) = x • S (T v) + y • J (S (T v)) := by
      rw [hSadd, hSsmul, hSsmul, hSJ]
    have hJn : ∀ p : V, J (-p) = -J p := fun p => by
      have e := hJsmul (-1) p
      simpa using e
    rw [hJn] at e1
    have e4 : S (z • v + w • J v) = -S (z • v + w • J v) :=
      calc S (z • v + w • J v) = z • S v + w • J (S v) := e2
        _ = x • -S (T v) + y • -J (S (T v)) := e1.symm
        _ = -(x • S (T v) + y • J (S (T v))) := by module
        _ = -S (x • T v + y • J (T v)) := by rw [e3]
        _ = -S (z • v + w • J v) := by rw [h v]
    have e5 : S (z • v + w • J v) = 0 := by
      have : (2 : ℝ) • S (z • v + w • J v) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e4]
        abel
      rcases smul_eq_zero.mp this with h2 | h2
      · norm_num at h2
      · exact h2
    have e6 := hS2 (z • v + w • J v)
    rw [e5] at e6
    have hS0 : S 0 = 0 := by
      have e := hSsmul 0 0
      simpa using e
    rw [hS0] at e6
    exact neg_eq_zero.mp e6.symm
  have hz : z = 0 ∧ w = 0 := by
    have e := hzw a
    have hBz : ∀ p : V, B p 0 = 0 := fun p => by
      have e' := hB4 0 p 0
      simpa using e'
    have ea := congrArg (B a) e
    have eJa := congrArg (B (J a)) e
    rw [hB3, hB4, hB4, hBz] at ea eJa
    rw [haa, g.1] at ea
    rw [g.2.1, g.2.2.1] at eJa
    constructor <;> linarith
  obtain ⟨hz0, hw0⟩ := hz
  obtain ⟨v0, hv0⟩ := hT0
  have e := h v0
  rw [hz0, hw0, zero_smul, zero_smul, add_zero] at e
  have eJ : x • J (T v0) + (-y) • T v0 = 0 := by
    have e' := congrArg J e
    rw [hJadd, hJsmul, hJsmul, hJsq] at e'
    have hJ0 : J 0 = 0 := by
      have e'' := hJsmul 0 0
      simpa using e''
    rw [hJ0] at e'
    rw [← e']
    module
  have hsum : (x * x + y * y) • T v0 = 0 := by
    have : (x * x + y * y) • T v0 = x • (x • T v0 + y • J (T v0)) - y • (x • J (T v0) + (-y) • T v0) := by
      module
    rw [this, e, eJ]
    simp
  rcases smul_eq_zero.mp hsum with h2 | h2
  · refine ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y], hz0, hw0⟩
  · exact absurd h2 hv0

/-- 6. Where ways meet, each going straight or carried across, the joining's two numbers are counts. -/
theorem where_ways_meet_the_joinings_two_numbers_are_counts (T : V → V) (v : V) :
    ∀ ways : List Bool,
      (ways.map (fun carried => if carried then T v else v)).sum =
        (ways.count false : ℝ) • v + (ways.count true : ℝ) • T v := by
  intro ways
  induction ways with
  | nil => simp
  | cons c ways ih =>
    cases c
    · simp only [List.map_cons, List.sum_cons, ih, List.count_cons_self, List.count_cons_of_ne
        (by decide : (false : Bool) ≠ true)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      module
    · simp only [List.map_cons, List.sum_cons, ih, List.count_cons_self, List.count_cons_of_ne
        (by decide : (true : Bool) ≠ false)]
      simp only [↓reduceIte]
      push_cast
      module

/-- 7. The main theorem: on any space meeting the checklist, a mix with plain counts, neither nought, that
taken four times is a two-part number times doing nothing makes the joiner done twice the reverse up to size. -/
theorem a_mix_with_counts_that_comes_back_in_four_makes_the_joiner_done_twice_the_reverse_up_to_size
    (B : V → V → ℝ) (J : V → V) (a b : V) (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (T : V → V)
    (hTadd : ∀ x y : V, T (x + y) = T x + T y) (hTsmul : ∀ (r : ℝ) (x : V), T (r • x) = r • T x)
    (hTJ : ∀ x : V, T (J x) = J (T x)) (hTS : ∀ x : V, T (S x) = -(S (T x))) (hT0 : ∃ v : V, T v ≠ 0)
    (c s : ℝ) (hc0 : c ≠ 0) (hs0 : s ≠ 0) (m1 m2 : ℝ)
    (hM : ∀ v : V, (fun w => c • w + s • T w)^[4] v = m1 • v + m2 • J v) :
    (∀ v : V, T (T v) = (-(c ^ 2 / s ^ 2)) • v) ∧ 0 < c ^ 2 / s ^ 2 ∧ m1 = -(4 * c ^ 4) ∧ m2 = 0 := by
  obtain ⟨α, β, hTT⟩ := the_joiner_done_twice_is_one_two_part_number_times_doing_nothing B J a b hc S hSadd
    hSsmul hSJ hSa hSb T hTadd hTsmul hTJ hTS
  have hJadd := hc.2.2.1
  have hJsmul := hc.2.2.2.1
  have hJsq := hc.2.2.2.2.1
  have hTJT : ∀ v : V, T (J (T v)) = J (α • v + β • J v) := fun v => by rw [hTJ, hTT]
  -- the mix taken twice
  have hM2 : ∀ v : V, c • (c • v + s • T v) + s • T (c • v + s • T v) =
      (c * c + s * s * α) • v + (s * s * β) • J v + (2 * c * s) • T v := by
    intro v
    rw [hTadd, hTsmul, hTsmul, hTT]
    module
  -- the mix taken four times, written out
  have hM4 : ∀ v : V, (fun w => c • w + s • T w)^[4] v =
      ((c * c + s * s * α) * (c * c + s * s * α) - (s * s * β) * (s * s * β) + (2 * c * s) * (2 * c * s) * α) • v
      + (2 * (c * c + s * s * α) * (s * s * β) + (2 * c * s) * (2 * c * s) * β) • J v
      + (2 * (c * c + s * s * α) * (2 * c * s)) • T v + (2 * (s * s * β) * (2 * c * s)) • J (T v) := by
    intro v
    show c • (c • (c • (c • v + s • T v) + s • T (c • v + s • T v)) +
        s • T (c • (c • v + s • T v) + s • T (c • v + s • T v))) +
      s • T (c • (c • (c • v + s • T v) + s • T (c • v + s • T v)) +
        s • T (c • (c • v + s • T v) + s • T (c • v + s • T v))) = _
    rw [hM2 v, hM2]
    simp only [hTadd, hTsmul, hTJ, hTT, hJadd, hJsmul, hJsq]
    module
  have key : ∀ v : V, (2 * (c * c + s * s * α) * (2 * c * s)) • T v + (2 * (s * s * β) * (2 * c * s)) • J (T v) =
      (m1 - ((c * c + s * s * α) * (c * c + s * s * α) - (s * s * β) * (s * s * β) + (2 * c * s) * (2 * c * s) * α)) • v
      + (m2 - (2 * (c * c + s * s * α) * (s * s * β) + (2 * c * s) * (2 * c * s) * β)) • J v := by
    intro v
    have e := hM v
    rw [hM4] at e
    linear_combination (norm := module) e
  obtain ⟨hx, hy, hz, hw⟩ := if_the_joiner_is_not_nought_it_is_no_mix_of_doing_nothing B J a b
    hc S hSadd hSsmul hSJ hSa hSb T hTS hT0 _ _ _ _ key
  have hC : 2 * c * s ≠ 0 := by positivity
  have hA : c * c + s * s * α = 0 := by
    have : 2 * (c * c + s * s * α) * (2 * c * s) = 0 := hx
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hC
  have hBc : s * s * β = 0 := by
    have : 2 * (s * s * β) * (2 * c * s) = 0 := hy
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hC
  have hss : s * s ≠ 0 := mul_ne_zero hs0 hs0
  have hβ : β = 0 := by
    rcases mul_eq_zero.mp hBc with h2 | h2
    · exact absurd h2 hss
    · exact h2
  have hα : α = -(c ^ 2 / s ^ 2) := by
    field_simp
    linear_combination hA
  refine ⟨?_, by positivity, ?_, ?_⟩
  · intro v
    rw [hTT, hβ, hα, zero_smul, add_zero]
  · have e := sub_eq_zero.mp hz
    rw [e, hA, hBc, hα]
    field_simp
    ring
  · have e := sub_eq_zero.mp hw
    rw [e, hA, hBc, hβ]
    ring

/-- 8. A witness: on four real coordinates the joiner that turns the first arm a quarter forward and the
second a quarter back meets every hypothesis, and with counts one and one comes back in four as minus four. -/
theorem a_witness_on_four_real_coordinates :
    IsTwoComponentCarrier coordCross coordQuarter (1, 0, 0, 0) (0, 0, 1, 0) ∧
    (∀ x y : ℝ × ℝ × ℝ × ℝ,
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) (x + y) =
        (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) x +
          (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) y) ∧
    (∀ (r : ℝ) (x : ℝ × ℝ × ℝ × ℝ),
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) (r • x) =
        r • (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) x) ∧
    ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) (1, 0, 0, 0) = (0, 0, 1, 0)) ∧
    ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) (0, 0, 1, 0) = -(1, 0, 0, 0)) ∧
    (∀ x y : ℝ × ℝ × ℝ × ℝ,
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) (x + y) =
        (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) x +
          (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) y) ∧
    (∀ (r : ℝ) (x : ℝ × ℝ × ℝ × ℝ),
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) (r • x) =
        r • (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) x) ∧
    ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) (1, 0, 0, 0) ≠ 0) ∧
    (∀ x : ℝ × ℝ × ℝ × ℝ,
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) (coordQuarter x) =
        coordQuarter ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) x)) ∧
    (∀ x : ℝ × ℝ × ℝ × ℝ,
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) (coordQuarter x) =
        coordQuarter ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) x)) ∧
    (∀ x : ℝ × ℝ × ℝ × ℝ,
      (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1))
        ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1)) x) =
      -((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.2.1, -p.2.2.2, p.1, p.2.1))
        ((fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) x))) ∧
    (∀ v : ℝ × ℝ × ℝ × ℝ,
      (fun w : ℝ × ℝ × ℝ × ℝ => (1 : ℝ) • w + (1 : ℝ) •
        (fun p : ℝ × ℝ × ℝ × ℝ => (-p.2.1, p.1, p.2.2.2, -p.2.2.1)) w)^[4] v = (-4 : ℝ) • v) := by
  refine ⟨coordinate_space_is_carrier, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  · intro r x
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_neg]
  · simp
  · simp
  · intro x y
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  · intro r x
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_neg]
  · intro h
    have e := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) h
    norm_num at e
  · intro x
    simp only [coordQuarter, neg_neg]
  · intro x
    simp only [coordQuarter, neg_neg]
  · intro x
    simp only [Prod.neg_mk, neg_neg]
  · intro v
    obtain ⟨v1, v2, v3, v4⟩ := v
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, one_smul,
      Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    ext <;> simp <;> ring

/-- 9. A control: the joiner that leaves the first arm and reverses the second goes with the common quarter turn
and turns the knock of the side round, but done twice it is doing nothing; so on any space meeting the
checklist no mix of such a joiner by plain counts comes back in four. -/
theorem a_control_a_joiner_that_done_twice_is_doing_nothing_has_no_mix_by_counts_that_comes_back_in_four
    (B : V → V → ℝ) (J : V → V) (a b : V) (hc : IsTwoComponentCarrier B J a b) (S : V → V)
    (hSadd : ∀ x y : V, S (x + y) = S x + S y) (hSsmul : ∀ (r : ℝ) (x : V), S (r • x) = r • S x)
    (hSJ : ∀ x : V, S (J x) = J (S x)) (hSa : S a = b) (hSb : S b = -a) (D : V → V)
    (hDadd : ∀ x y : V, D (x + y) = D x + D y) (hDsmul : ∀ (r : ℝ) (x : V), D (r • x) = r • D x)
    (hDJ : ∀ x : V, D (J x) = J (D x)) (hDS : ∀ x : V, D (S x) = -(S (D x))) (hD0 : ∃ v : V, D v ≠ 0)
    (hDD : ∀ v : V, D (D v) = v) (c s : ℝ) (hc0 : c ≠ 0) (hs0 : s ≠ 0) (m1 m2 : ℝ) :
    ¬ ∀ v : V, (fun w => c • w + s • D w)^[4] v = m1 • v + m2 • J v := by
  intro hM
  obtain ⟨hDD', hk, _, _⟩ := a_mix_with_counts_that_comes_back_in_four_makes_the_joiner_done_twice_the_reverse_up_to_size
    B J a b hc S hSadd hSsmul hSJ hSa hSb D hDadd hDsmul hDJ hDS hD0 c s hc0 hs0 m1 m2 hM
  have e := hDD' a
  rw [hDD] at e
  have ea := congrArg (B a) e
  obtain ⟨⟨_, _, _, hB4⟩, _, _, _, _, _, haa, _⟩ := hc
  rw [hB4, haa] at ea
  linarith

end APFPaper5.K3.JoinerOnTheCarrier
