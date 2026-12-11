/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 317, 2026-11-30; not gated, not reviewed)
name: APFOne_holding_the_first_axis_the_rounds_potential_is_kept_on_average_off_a_disc_so_a_numbers_other_two_coordinates_come_near_with_weight_as_near_one_as_asked
title: Holding the first axis, the round's potential is kept on average off a disc, so a number's other two
 coordinates come near, with weight as near one as asked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 17:57 Pacific: "proceed". This seat's plan for the walk home (NOTE of
 15:57), step W3; its pass 315 (stopExp, numWalk, holdPol, target_near_one, out_of_measure) and this pass's Def. Pass
 297's quarterNext and qwBranch. Mathlib's derivative of the log and the mean value theorem.
status: THEOREMS, from the files named.
statement:
 1. hgap_deriv, hgap_diffOn, log_le_cubic, inv_ge_cubic: for u > -1, log(1 + u) ≤ u - u²/2 + u³/3 and 1/(1 + u) ≥ 1 - u + u² - u³.
 2. term_bound, round_kept: for any finite family of steps of squared size at most 8, weights at least nought summing
    to one, and the first three moments of N = 2⟨x, ξ⟩ + |ξ|² equal to 10/3, (20/3)|x|² + 52/3 and 104|x|² + 328/3,
    the potential's average after a step is at most its value wherever |x|² ≥ 100. The margin is
    (-14 s² + (9688/9) s + 1312)/s⁴ ≤ 0, s = |x|².
 3. pot0_sum, mom1, mom2, mom3, qw_nonneg, qw_sum, round_size, quarter_round_kept: the one world's round from context
    2 (the quarter word, then the x-reading on the second axis, then on the third) is such a family, its moments
    computed from pass 297's table; so the quarter word's step keeps the round's potential on average.
 4. G2_nonneg, near_point, potAt_nonneg, potAt0, potAt1, potAt2, roundPot_eq, qnext2, tab2_small, dy_sq, dz_sq, sg_sq,
    disc_far: the potential is at least nought near points at distance ten or more, and the round's potential there
    is potAt itself.
 5. roundPot_kept: holding the first axis (holdPol 0), off the disc the round's potential is kept on average at every
    step: at contexts 0 and 1 exactly, at context 2 by item 3.
 6. G2_ge, pot_far, roundPot_ge_pot, far_level, outB: past squared distance ⌈2(e^(R+1) + 14)⌉ the round's potential is
    at least R; and from every state not stopped, a branch of weight at least a twenty-fourth moves outward, lowering
    the distance left to that level.
 7. the_other_two_coordinates_come_near: holding the first axis, from every situation, for every (P1, P2) and every
    ε > 0, some level R and number of steps give the walk stopped at the disc or at R weight at least 1 - ε on the
    disc.
note: This is step W3 of the plan: a fair walk in two dimensions comes to less than ten from any point, from every distance,
 by a function kept on average (in place of Pólya's count). Steps W4 and W5, and their delivery as a helper program,
 remain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ThePlanesPotentialLogOfTheSquaredDistanceLessTwelveOverItAveragedOverARoundsPendingStepsAndTheQuarterWordsMovesFromContextTwo
import Theorems.Thm_APFOne_a_walk_kept_on_average_with_a_way_out_reaches_its_target_with_weight_as_near_one_as_asked_and_holding_one_axis_a_numbers_first_coordinate_reaches_any_value
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFOne.QuarterRaw APFOne.Walks APFOne.WalkThm APFOne.Plane

namespace APFOne.PlaneThm

theorem hgap_deriv (x : ℝ) (hx : -1 < x) : HasDerivAt hgap (x ^ 3 / (1 + x)) x := by
  have h1 : (1 + x) ≠ 0 := by linarith
  have e : hgap = fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) := rfl
  rw [e]
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add
    (((hasDerivAt_id' x).pow 3).div_const 3)).sub (((hasDerivAt_id' x).const_add 1).log h1))
  field_simp
  ring

theorem hgap_diffOn (D : Set ℝ) (hD : ∀ x ∈ D, -1 < x) : DifferentiableOn ℝ hgap D := by
  have e : hgap = fun y => (y - y ^ 2 / 2 + y ^ 3 / 3) - Real.log (1 + y) := rfl
  rw [e]
  refine DifferentiableOn.sub ?_ ?_
  · exact (by fun_prop : Differentiable ℝ (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 3)).differentiableOn
  · exact DifferentiableOn.log (by fun_prop) (fun x hx => by have := hD x hx; linarith)

theorem log_le_cubic (u : ℝ) (hu : -1 < u) : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have key : 0 ≤ hgap u := by
    have h0 : hgap 0 = 0 := by simp [hgap]
    rcases le_total 0 u with h | h
    · have hm : MonotoneOn hgap (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (hgap_diffOn _ (fun y hy => by simp at hy; linarith)).continuousOn
        · rw [interior_Ici]
          exact hgap_diffOn _ (fun y hy => by simp at hy; linarith)
        · intro y hy
          rw [interior_Ici] at hy
          simp only [Set.mem_Ioi] at hy
          rw [(hgap_deriv y (by linarith)).deriv]
          positivity
      have := hm (Set.mem_Ici.mpr (le_refl 0)) (show u ∈ Set.Ici 0 from h) h
      linarith
    · have hm : AntitoneOn hgap (Set.Ioc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) ?_ ?_ ?_
        · exact (hgap_diffOn _ (fun y hy => hy.1)).continuousOn
        · rw [interior_Ioc]
          exact hgap_diffOn _ (fun y hy => hy.1)
        · intro y hy
          rw [interior_Ioc] at hy
          rw [(hgap_deriv y hy.1).deriv]
          have h1 : 0 < 1 + y := by linarith [hy.1]
          have h2 : y ^ 3 ≤ 0 := by nlinarith [hy.2, sq_nonneg y]
          exact div_nonpos_of_nonpos_of_nonneg h2 h1.le
      have := hm ⟨hu, h⟩ ⟨by norm_num, le_refl 0⟩ h
      linarith
  unfold hgap at key
  linarith

theorem inv_ge_cubic (u : ℝ) (hu : -1 < u) : 1 - u + u ^ 2 - u ^ 3 ≤ 1 / (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  rw [le_div_iff₀ h1]
  nlinarith [pow_nonneg (sq_nonneg u) 2]


theorem term_bound (a b x1 x2 : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2) (hx : x1 ^ 2 + x2 ^ 2 ≤ 8) :
    G2 (a + x1) (b + x2) ≤ Real.log (a ^ 2 + b ^ 2) +
      ((2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2) -
        ((2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2)) ^ 2 / 2 +
        ((2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2)) ^ 3 / 3) -
      12 / (a ^ 2 + b ^ 2) * (1 - (2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2) +
        ((2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2)) ^ 2 -
        ((2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / (a ^ 2 + b ^ 2)) ^ 3) := by
  set s := a ^ 2 + b ^ 2 with hsdef
  set u := (2 * (a * x1 + b * x2) + x1 ^ 2 + x2 ^ 2) / s with hu
  have hs0 : 0 < s := by linarith
  have hs0' : s ≠ 0 := hs0.ne'
  have hy : (a + x1) ^ 2 + (b + x2) ^ 2 = s * (1 + u) := by
    rw [hu]; field_simp; rw [hsdef]; ring
  have hpos : 0 < (a + x1) ^ 2 + (b + x2) ^ 2 := by
    by_contra hcon0
    have hcon := le_of_not_gt hcon0
    have e1 : (a + x1) ^ 2 = 0 := by nlinarith [sq_nonneg (a + x1), sq_nonneg (b + x2)]
    have e2 : (b + x2) ^ 2 = 0 := by nlinarith [sq_nonneg (a + x1), sq_nonneg (b + x2)]
    have ha : a = -x1 := by nlinarith [pow_eq_zero_iff (n := 2) (a := a + x1) two_ne_zero |>.mp e1]
    have hb : b = -x2 := by nlinarith [pow_eq_zero_iff (n := 2) (a := b + x2) two_ne_zero |>.mp e2]
    have : s ≤ 8 := by rw [hsdef, ha, hb]; nlinarith
    linarith
  have hu1 : -1 < u := by
    have : 0 < s * (1 + u) := hy ▸ hpos
    have : 0 < 1 + u := by
      by_contra h0; have h := le_of_not_gt h0; nlinarith
    linarith
  unfold G2
  rw [hy, Real.log_mul hs0.ne' (by linarith)]
  have hl := log_le_cubic u hu1
  have hi := inv_ge_cubic u hu1
  have h12 : 12 / (s * (1 + u)) = 12 / s * (1 / (1 + u)) := by field_simp
  rw [h12]
  have : 12 / s * (1 - u + u ^ 2 - u ^ 3) ≤ 12 / s * (1 / (1 + u)) :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  linarith

/-- **A round's walk keeps the potential on average, far out.** For a family of steps of size at most `√8` with weights
summing to one, whose first three moments of `N = 2 ⟨x, ξ⟩ + |ξ|²` are those of the one world's round, the potential's
average after a step is at most its value, wherever `|x|² ≥ 100`. -/
theorem round_kept {ι : Type} [Fintype ι] (p x1 x2 : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (hx : ∀ k, x1 k ^ 2 + x2 k ^ 2 ≤ 8) (a b : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2)
    (m1 : ∑ k, p k * (2 * (a * x1 k + b * x2 k) + x1 k ^ 2 + x2 k ^ 2) = 10 / 3)
    (m2 : ∑ k, p k * (2 * (a * x1 k + b * x2 k) + x1 k ^ 2 + x2 k ^ 2) ^ 2 = 20 / 3 * (a ^ 2 + b ^ 2) + 52 / 3)
    (m3 : ∑ k, p k * (2 * (a * x1 k + b * x2 k) + x1 k ^ 2 + x2 k ^ 2) ^ 3 = 104 * (a ^ 2 + b ^ 2) + 328 / 3) :
    ∑ k, p k * G2 (a + x1 k) (b + x2 k) ≤ G2 a b := by
  set s := a ^ 2 + b ^ 2 with hsdef
  have hs0 : 0 < s := by linarith
  have hs0' : s ≠ 0 := hs0.ne'
  set N : ι → ℝ := fun k => 2 * (a * x1 k + b * x2 k) + x1 k ^ 2 + x2 k ^ 2 with hN
  have hstep : ∀ k, p k * G2 (a + x1 k) (b + x2 k) ≤
      p k * (Real.log s - 12 / s) + (1 / s + 12 / s ^ 2) * (p k * N k) +
        (-(1 / (2 * s ^ 2)) - 12 / s ^ 3) * (p k * N k ^ 2) + (1 / (3 * s ^ 3) + 12 / s ^ 4) * (p k * N k ^ 3) := by
    intro k
    have hb := term_bound a b (x1 k) (x2 k) hs (hx k)
    have he : Real.log s + (N k / s - (N k / s) ^ 2 / 2 + (N k / s) ^ 3 / 3) -
        12 / s * (1 - N k / s + (N k / s) ^ 2 - (N k / s) ^ 3) =
        (Real.log s - 12 / s) + (1 / s + 12 / s ^ 2) * N k + (-(1 / (2 * s ^ 2)) - 12 / s ^ 3) * N k ^ 2 +
          (1 / (3 * s ^ 3) + 12 / s ^ 4) * N k ^ 3 := by
      field_simp; ring
    have hb' : G2 (a + x1 k) (b + x2 k) ≤ (Real.log s - 12 / s) + (1 / s + 12 / s ^ 2) * N k +
        (-(1 / (2 * s ^ 2)) - 12 / s ^ 3) * N k ^ 2 + (1 / (3 * s ^ 3) + 12 / s ^ 4) * N k ^ 3 := by
      rw [← he]; exact hb
    have := mul_le_mul_of_nonneg_left hb' (hp k)
    nlinarith [this]
  refine (Finset.sum_le_sum (fun k _ => hstep k)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hp1, show (∑ k, p k * N k) = 10 / 3 from m1, show (∑ k, p k * N k ^ 2) = 20 / 3 * s + 52 / 3 from m2,
    show (∑ k, p k * N k ^ 3) = 104 * s + 328 / 3 from m3]
  have key : (1 / s + 12 / s ^ 2) * (10 / 3) + (-(1 / (2 * s ^ 2)) - 12 / s ^ 3) * (20 / 3 * s + 52 / 3) +
      (1 / (3 * s ^ 3) + 12 / s ^ 4) * (104 * s + 328 / 3) = (-14 * s ^ 2 + 9688 / 9 * s + 1312) / s ^ 4 := by
    field_simp; ring
  have hneg : (-14 * s ^ 2 + 9688 / 9 * s + 1312) / s ^ 4 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  unfold G2
  rw [← hsdef]
  linarith




theorem pot0_sum (d1 d2 : ℝ) : ∑ j : Fin 32, qw j * potAt 0 (d1 + dy j) (d2 + dz j) =
    ∑ k : Fin 32 × Fin 2 × Fin 2, qw k.1 / 4 * G2 (d1 + (dy k.1 + sg k.2.1)) (d2 + (dz k.1 + sg k.2.2)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sg, potAt]
  simp
  ring_nf

theorem G2_nonneg (y1 y2 : ℝ) (h : 20 ≤ y1 ^ 2 + y2 ^ 2) : 0 ≤ G2 y1 y2 := by
  unfold G2
  have hq : 0 < y1 ^ 2 + y2 ^ 2 := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hq
  have h1 : (y1 ^ 2 + y2 ^ 2)⁻¹ ≤ 1 / 20 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  have h2 : 12 / (y1 ^ 2 + y2 ^ 2) ≤ 12 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  linarith

theorem near_point (a b x1 x2 : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2) (hx : x1 ^ 2 + x2 ^ 2 ≤ 8) :
    20 ≤ (a + x1) ^ 2 + (b + x2) ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * x1), sq_nonneg (b + 2 * x2)]

theorem potAt_nonneg (c : Fin 3) (a b m1 m2 : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2) (hm : m1 ^ 2 + m2 ^ 2 ≤ 2) :
    0 ≤ potAt c (a + m1) (b + m2) := by
  have g : ∀ t1 t2 : ℝ, t1 ^ 2 + t2 ^ 2 ≤ 2 → 0 ≤ G2 (a + m1 + t1) (b + m2 + t2) := by
    intro t1 t2 ht
    have := near_point a b (m1 + t1) (m2 + t2) hs (by nlinarith [sq_nonneg (m1 - t1), sq_nonneg (m2 - t2)])
    exact G2_nonneg _ _ (by rw [add_assoc a, add_assoc b]; exact this)
  unfold potAt
  split_ifs
  · have := g 0 0 (by norm_num); simpa using this
  · have h1 := g 0 1 (by norm_num); have h2 := g 0 (-1) (by norm_num)
    simp only [add_zero, ← sub_eq_add_neg] at h1 h2
    positivity
  · have h1 := g 1 1 (by norm_num); have h2 := g 1 (-1) (by norm_num)
    have h3 := g (-1) 1 (by norm_num); have h4 := g (-1) (-1) (by norm_num)
    simp only [← sub_eq_add_neg] at h1 h2 h3 h4
    positivity

theorem potAt0 (d1 d2 : ℝ) : potAt 0 d1 d2 =
    (G2 (d1 + 1) (d2 + 1) + G2 (d1 + 1) (d2 - 1) + G2 (d1 - 1) (d2 + 1) + G2 (d1 - 1) (d2 - 1)) / 4 := by
  unfold potAt; rw [if_neg (by decide), if_neg (by decide)]

theorem potAt1 (d1 d2 : ℝ) : potAt 1 d1 d2 = (G2 d1 (d2 + 1) + G2 d1 (d2 - 1)) / 2 := by
  unfold potAt; rw [if_neg (by decide), if_pos rfl]

theorem potAt2 (d1 d2 : ℝ) : potAt 2 d1 d2 = G2 d1 d2 := by
  unfold potAt; rw [if_pos rfl]


theorem roundPot_eq (P1 P2 : ℤ) (y : Sit) (a b m1 m2 : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2) (hm : m1 ^ 2 + m2 ^ 2 ≤ 2)
    (h1 : ((y.2.2.y - P1 : ℤ) : ℝ) = a + m1) (h2 : ((y.2.2.z - P2 : ℤ) : ℝ) = b + m2) :
    roundPot P1 P2 y = potAt y.2.1 (a + m1) (b + m2) := by
  unfold roundPot
  rw [h1, h2]
  exact max_eq_right (potAt_nonneg _ a b m1 m2 hs hm)

theorem qnext2 (b : Bool) (p : V3) (j : Fin 32) :
    quarterNext (b, 2, p) j = if j.val < 16 then (b, 0, APFOne.TubeForm.vadd p (qwBranch 2 j).2.2.1) else (!b, 0, p) := by
  have hs : (qwBranch 2 j).1 = decide (j.val < 16) := by revert j; decide
  unfold quarterNext
  rw [hs]
  by_cases h : j.val < 16
  · simp only [h, decide_true, if_true]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rfl

theorem tab2_small : ∀ j : Fin 32, j.val < 16 → (qwBranch 2 j).2.2.1.y ^ 2 ≤ 1 ∧ (qwBranch 2 j).2.2.1.z ^ 2 ≤ 1 ∧
    (qwBranch 2 j).2.2.1.x = 0 := by decide

theorem dy_sq (j : Fin 32) : dy j ^ 2 ≤ 1 := by
  unfold dy; split_ifs with h
  · exact_mod_cast (tab2_small j h).1
  · norm_num

theorem dz_sq (j : Fin 32) : dz j ^ 2 ≤ 1 := by
  unfold dz; split_ifs with h
  · exact_mod_cast (tab2_small j h).2.1
  · norm_num

theorem sg_sq (t : Fin 2) : sg t ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num

theorem round_size (k : Fin 32 × Fin 2 × Fin 2) : (dy k.1 + sg k.2.1) ^ 2 + (dz k.1 + sg k.2.2) ^ 2 ≤ 8 := by
  nlinarith [dy_sq k.1, dz_sq k.1, sg_sq k.2.1, sg_sq k.2.2, sq_nonneg (dy k.1 - sg k.2.1),
    sq_nonneg (dz k.1 - sg k.2.2)]

theorem mom1 (a b : ℝ) : ∑ k : Fin 32 × Fin 2 × Fin 2, qw k.1 / 4 *
    (2 * (a * (dy k.1 + sg k.2.1) + b * (dz k.1 + sg k.2.2)) + (dy k.1 + sg k.2.1) ^ 2 + (dz k.1 + sg k.2.2) ^ 2) =
    10 / 3 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, qw, dy, dz, sg, qwBranch]
  ring

theorem mom2 (a b : ℝ) : ∑ k : Fin 32 × Fin 2 × Fin 2, qw k.1 / 4 *
    (2 * (a * (dy k.1 + sg k.2.1) + b * (dz k.1 + sg k.2.2)) + (dy k.1 + sg k.2.1) ^ 2 + (dz k.1 + sg k.2.2) ^ 2) ^ 2 =
    20 / 3 * (a ^ 2 + b ^ 2) + 52 / 3 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, qw, dy, dz, sg, qwBranch]
  ring

theorem mom3 (a b : ℝ) : ∑ k : Fin 32 × Fin 2 × Fin 2, qw k.1 / 4 *
    (2 * (a * (dy k.1 + sg k.2.1) + b * (dz k.1 + sg k.2.2)) + (dy k.1 + sg k.2.1) ^ 2 + (dz k.1 + sg k.2.2) ^ 2) ^ 3 =
    104 * (a ^ 2 + b ^ 2) + 328 / 3 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, qw, dy, dz, sg, qwBranch]
  ring

theorem qw_nonneg (k : Fin 32 × Fin 2 × Fin 2) : 0 ≤ qw k.1 / 4 := by unfold qw; split_ifs <;> norm_num

theorem qw_sum : ∑ k : Fin 32 × Fin 2 × Fin 2, qw k.1 / 4 = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, qw]
  norm_num

/-- **The quarter word's step keeps the round's potential on average, off the disc.** -/
theorem quarter_round_kept (a b : ℝ) (hs : 100 ≤ a ^ 2 + b ^ 2) :
    ∑ j : Fin 32, qw j * potAt 0 (a + dy j) (b + dz j) ≤ G2 a b := by
  rw [pot0_sum]
  have h := round_kept (fun k : Fin 32 × Fin 2 × Fin 2 => qw k.1 / 4) (fun k => dy k.1 + sg k.2.1)
    (fun k => dz k.1 + sg k.2.2) qw_nonneg qw_sum round_size a b hs
  have h1 := mom1 a b
  have h2 := mom2 a b
  have h3 := mom3 a b
  exact h h1 h2 h3

theorem disc_far (P1 P2 : ℤ) (x : Sit) (hx : inDisc P1 P2 x = false) :
    100 ≤ ((x.2.2.y - P1 : ℤ) : ℝ) ^ 2 + ((x.2.2.z - P2 : ℤ) : ℝ) ^ 2 := by
  unfold inDisc at hx
  have h : ¬ ((x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2 < 100) := by simpa using hx
  have h' : (100 : ℤ) ≤ (x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2 := le_of_not_gt h
  exact_mod_cast h'

/-- **Holding the first axis, the round potential is kept on average off the disc.** -/
theorem roundPot_kept (P1 P2 : ℤ) (x : Sit) (hx : inDisc P1 P2 x = false) :
    ∑ j : Fin 32, (numWalk (holdPol 0)).w x j * roundPot P1 P2 ((numWalk (holdPol 0)).nx x j) ≤
      roundPot P1 P2 x := by
  have hs := disc_far P1 P2 x hx
  obtain ⟨b, c, p⟩ := x
  set a : ℝ := ((p.y - P1 : ℤ) : ℝ) with ha
  set bb : ℝ := ((p.z - P2 : ℤ) : ℝ) with hb
  have hx0 : roundPot P1 P2 (b, c, p) = potAt c a bb := by
    have := roundPot_eq P1 P2 (b, c, p) a bb 0 0 hs (by norm_num) (by simp [ha]) (by simp [hb])
    simpa using this
  rw [hx0]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · -- context 0: the x-reading along the second axis
    have e0 : roundPot P1 P2 (b, 1, ahead 1 p) = potAt 1 (a + 1) (bb + 0) :=
      roundPot_eq P1 P2 _ a bb 1 0 hs (by norm_num) (by simp [ahead, ha]; ring) (by simp [ahead, hb])
    have e1 : roundPot P1 P2 (b, 1, behind 1 p) = potAt 1 (a + -1) (bb + 0) :=
      roundPot_eq P1 P2 _ a bb (-1) 0 hs (by norm_num) (by simp [behind, ha]; ring) (by simp [behind, hb])
    simp [numWalk, holdPol, Fin.sum_univ_succ]
    rw [e0, e1, potAt1, potAt1, potAt0]
    apply le_of_eq
    ring_nf
  · -- context 1: the x-reading along the third axis
    have e0 : roundPot P1 P2 (b, 2, ahead 2 p) = potAt 2 (a + 0) (bb + 1) :=
      roundPot_eq P1 P2 _ a bb 0 1 hs (by norm_num) (by simp [ahead, ha]) (by simp [ahead, hb]; ring)
    have e1 : roundPot P1 P2 (b, 2, behind 2 p) = potAt 2 (a + 0) (bb + -1) :=
      roundPot_eq P1 P2 _ a bb 0 (-1) hs (by norm_num) (by simp [behind, ha]) (by simp [behind, hb]; ring)
    simp [numWalk, holdPol, Fin.sum_univ_succ]
    rw [e0, e1, potAt2, potAt2, potAt1]
    apply le_of_eq
    ring_nf
  · -- context 2: the quarter word, moving the second and third axes
    have hq : ∀ j : Fin 32, (numWalk (holdPol 0)).w (b, 2, p) j * roundPot P1 P2 ((numWalk (holdPol 0)).nx (b, 2, p) j) =
        qw j * potAt 0 (a + dy j) (bb + dz j) := by
      intro j
      have hw : (numWalk (holdPol 0)).w (b, 2, p) j = qw j := by
        simp [numWalk, holdPol, qw]
      have hn : (numWalk (holdPol 0)).nx (b, 2, p) j = quarterNext (b, 2, p) j := by
        simp [numWalk, holdPol]
      rw [hw, hn, qnext2]
      congr 1
      by_cases h : j.val < 16
      · rw [if_pos h]
        refine roundPot_eq P1 P2 _ a bb (dy j) (dz j) hs (by nlinarith [dy_sq j, dz_sq j]) ?_ ?_
        · simp [APFOne.TubeForm.vadd, ha, dy, h]; ring
        · simp [APFOne.TubeForm.vadd, hb, dz, h]; ring
      · rw [if_neg h]
        have := roundPot_eq P1 P2 (!b, 0, p) a bb 0 0 hs (by norm_num) (by simp [ha]) (by simp [hb])
        simpa [dy, dz, h] using this
    rw [Finset.sum_congr rfl (fun j _ => hq j), potAt2]
    exact quarter_round_kept a bb hs

theorem G2_ge (y1 y2 R : ℝ) (h : Real.exp (R + 1) + 12 ≤ y1 ^ 2 + y2 ^ 2) : R ≤ G2 y1 y2 := by
  unfold G2
  have he := Real.exp_pos (R + 1)
  have hq : 0 < y1 ^ 2 + y2 ^ 2 := by linarith
  have hl : R + 1 ≤ Real.log (y1 ^ 2 + y2 ^ 2) := by
    rw [← Real.log_exp (R + 1)]
    exact Real.log_le_log he (by linarith)
  have h12 : 12 / (y1 ^ 2 + y2 ^ 2) ≤ 1 := by rw [div_le_one hq]; linarith
  linarith

theorem pot_far (c : Fin 3) (a b R : ℝ) (h : 2 * (Real.exp (R + 1) + 14) ≤ a ^ 2 + b ^ 2) : R ≤ potAt c a b := by
  have g : ∀ t1 t2 : ℝ, t1 ^ 2 + t2 ^ 2 ≤ 2 → R ≤ G2 (a + t1) (b + t2) := by
    intro t1 t2 ht
    apply G2_ge
    nlinarith [sq_nonneg (a + 2 * t1), sq_nonneg (b + 2 * t2)]
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [potAt0]
    have h1 := g 1 1 (by norm_num); have h2 := g 1 (-1) (by norm_num)
    have h3 := g (-1) 1 (by norm_num); have h4 := g (-1) (-1) (by norm_num)
    simp only [← sub_eq_add_neg] at h1 h2 h3 h4
    linarith
  · rw [potAt1]
    have h1 := g 0 1 (by norm_num); have h2 := g 0 (-1) (by norm_num)
    simp only [add_zero, ← sub_eq_add_neg] at h1 h2
    linarith
  · rw [potAt2]
    have := g 0 0 (by norm_num); simpa using this

theorem roundPot_ge_pot (P1 P2 : ℤ) (x : Sit) :
    potAt x.2.1 ((x.2.2.y - P1 : ℤ) : ℝ) ((x.2.2.z - P2 : ℤ) : ℝ) ≤ roundPot P1 P2 x := le_max_right _ _

/-- The level past which the round potential is at least `R`. -/
theorem far_level (P1 P2 : ℤ) (R : ℝ) (x : Sit)
    (h : ⌈2 * (Real.exp (R + 1) + 14)⌉ ≤ (x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2) : R ≤ roundPot P1 P2 x := by
  refine le_trans ?_ (roundPot_ge_pot P1 P2 x)
  apply pot_far
  have h1 := Int.le_ceil (2 * (Real.exp (R + 1) + 14))
  have h2 : ((⌈2 * (Real.exp (R + 1) + 14)⌉ : ℤ) : ℝ) ≤ (((x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2 ⊢
  linarith

theorem outB (P1 P2 : ℤ) (R : ℝ) (x : Sit)
    (hx : (inDisc P1 P2 x || decide (R ≤ roundPot P1 P2 x)) = false) :
    ∃ S : Finset (Fin 32), (1 / 24 : ℝ) ≤ ∑ j ∈ S, (numWalk (holdPol 0)).w x j ∧
      ∀ j ∈ S, (inDisc P1 P2 ((numWalk (holdPol 0)).nx x j) ||
        decide (R ≤ roundPot P1 P2 ((numWalk (holdPol 0)).nx x j))) = true ∨
        (⌈2 * (Real.exp (R + 1) + 14)⌉ - ((((numWalk (holdPol 0)).nx x j).2.2.y - P1) ^ 2 +
          (((numWalk (holdPol 0)).nx x j).2.2.z - P2) ^ 2)).toNat <
        (⌈2 * (Real.exp (R + 1) + 14)⌉ - ((x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2)).toNat := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
  obtain ⟨hd, hR⟩ := hx
  set K : ℤ := ⌈2 * (Real.exp (R + 1) + 14)⌉ with hK
  have hlt : (x.2.2.y - P1) ^ 2 + (x.2.2.z - P2) ^ 2 < K := by
    by_contra hcon
    exact hR (far_level P1 P2 R x (le_of_not_gt hcon))
  obtain ⟨b, c, p⟩ := x
  simp only at hlt
  set d1 : ℤ := p.y - P1 with hd1
  set d2 : ℤ := p.z - P2 with hd2
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · by_cases hs : 0 ≤ d1
    · refine ⟨{0}, by simp [numWalk, holdPol]; norm_num, fun j hj => Or.inr ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simp only [numWalk, holdPol]
      simp [ahead]
      have : (p.y + 1 - P1) ^ 2 + (p.z - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
      omega
    · refine ⟨{1}, by simp [numWalk, holdPol]; norm_num, fun j hj => Or.inr ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simp only [numWalk, holdPol]
      simp [behind]
      have : (p.y - 1 - P1) ^ 2 + (p.z - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
      omega
  · by_cases hs : 0 ≤ d2
    · refine ⟨{0}, by simp [numWalk, holdPol]; norm_num, fun j hj => Or.inr ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simp only [numWalk, holdPol]
      simp [ahead]
      have : (p.y - P1) ^ 2 + (p.z + 1 - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
      omega
    · refine ⟨{1}, by simp [numWalk, holdPol]; norm_num, fun j hj => Or.inr ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simp only [numWalk, holdPol]
      simp [behind]
      have : (p.y - P1) ^ 2 + (p.z - 1 - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
      omega
  · by_cases hs1 : 0 ≤ d1
    · by_cases hs2 : 0 ≤ d2
      · refine ⟨{(6 : Fin 32)}, by simp [numWalk, holdPol], fun j hj => Or.inr ?_⟩
        simp only [Finset.mem_singleton] at hj; subst hj
        have hn : (numWalk (holdPol 0)).nx (b, 2, p) (6 : Fin 32) = quarterNext (b, 2, p) (6 : Fin 32) := by
          simp [numWalk, holdPol]
        rw [hn, qnext2, if_pos (by norm_num)]
        simp [APFOne.TubeForm.vadd, qwBranch]
        have : (p.y + (1) - P1) ^ 2 + (p.z + (1) - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
        omega
      · refine ⟨{(4 : Fin 32)}, by simp [numWalk, holdPol], fun j hj => Or.inr ?_⟩
        simp only [Finset.mem_singleton] at hj; subst hj
        have hn : (numWalk (holdPol 0)).nx (b, 2, p) (4 : Fin 32) = quarterNext (b, 2, p) (4 : Fin 32) := by
          simp [numWalk, holdPol]
        rw [hn, qnext2, if_pos (by norm_num)]
        simp [APFOne.TubeForm.vadd, qwBranch]
        have : (p.y + (1) - P1) ^ 2 + (p.z + (-1) - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
        omega
    · by_cases hs2 : 0 ≤ d2
      · refine ⟨{(2 : Fin 32)}, by simp [numWalk, holdPol], fun j hj => Or.inr ?_⟩
        simp only [Finset.mem_singleton] at hj; subst hj
        have hn : (numWalk (holdPol 0)).nx (b, 2, p) (2 : Fin 32) = quarterNext (b, 2, p) (2 : Fin 32) := by
          simp [numWalk, holdPol]
        rw [hn, qnext2, if_pos (by norm_num)]
        simp [APFOne.TubeForm.vadd, qwBranch]
        have : (p.y + (-1) - P1) ^ 2 + (p.z + (1) - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
        omega
      · refine ⟨{(0 : Fin 32)}, by simp [numWalk, holdPol], fun j hj => Or.inr ?_⟩
        simp only [Finset.mem_singleton] at hj; subst hj
        have hn : (numWalk (holdPol 0)).nx (b, 2, p) (0 : Fin 32) = quarterNext (b, 2, p) (0 : Fin 32) := by
          simp [numWalk, holdPol]
        rw [hn, qnext2, if_pos (by norm_num)]
        simp [APFOne.TubeForm.vadd, qwBranch]
        have : (p.y + (-1) - P1) ^ 2 + (p.z + (-1) - P2) ^ 2 ≥ d1 ^ 2 + d2 ^ 2 + 1 := by nlinarith
        omega

/-- **Holding the first axis, the other two coordinates come near.** -/
theorem the_other_two_coordinates_come_near (P1 P2 : ℤ) (x : Sit) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℝ) (n : ℕ), 1 - ε ≤ stopExp (numWalk (holdPol 0))
      (fun y => inDisc P1 P2 y || decide (R ≤ roundPot P1 P2 y)) (ind (inDisc P1 P2)) n x := by
  refine target_near_one (numWalk (holdPol 0)) (numWalk_nonneg _) (numWalk_sum _) (inDisc P1 P2)
    (roundPot P1 P2) (fun y => le_max_left _ _) (fun y hy => roundPot_kept P1 P2 y hy) ?_ x ε hε
  intro R hR
  set K : ℤ := ⌈2 * (Real.exp (R + 1) + 14)⌉ with hK
  refine ⟨K.toNat + 1, (1 / 24 : ℝ) ^ (K.toNat + 1), by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  intro y hy
  refine out_of_measure (numWalk (holdPol 0)) _ (numWalk_nonneg _)
    (fun z => (K - ((z.2.2.y - P1) ^ 2 + (z.2.2.z - P2) ^ 2)).toNat) (1 / 24) (by norm_num) (by norm_num)
    (fun z hz => outB P1 P2 R z hz) (K.toNat + 1) y hy ?_
  have : 0 ≤ (y.2.2.y - P1) ^ 2 + (y.2.2.z - P2) ^ 2 := by positivity
  omega

end APFOne.PlaneThm
