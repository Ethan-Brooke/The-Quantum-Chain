/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 315, 2026-11-30; not gated, not reviewed)
name: APFOne_a_walk_kept_on_average_with_a_way_out_reaches_its_target_with_weight_as_near_one_as_asked_and_holding_one_axis_a_numbers_first_coordinate_reaches_any_value
title: A walk with a function kept on average and a way out reaches its target with weight as near one as asked; and,
 holding the second axis, a number's first coordinate in the one world reaches any value
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 16:12 Pacific: "sib is making space, proceed". This seat's plan for
 the walk home (NOTE of 15:57), step W2. This pass's Def (Walk, stopExp, ind, numWalk, holdPol). Pass 297's
 quarterNext and qwBranch tables; the one world's ahead and behind.
status: THEOREMS, from the files named.
statement:
 1. stopExp_zero, stopExp_succ, stopExp_of_stop, stopExp_mono, stopExp_lin, stopExp_const, stopExp_super,
    stopExp_add, stopExp_nonneg: the stopped expectation is the function where the walk stops, is monotone and
    linear in the function, keeps constants where the weights sum to one, does not rise above a function kept on
    average, and after a + b steps is the expectation after a steps of the expectation after b.
 2. notStopped_pow: if from every state not stopped the walk stops in at most m steps with weight at least η, then
    after k m steps the weight not stopped is at most (1 - η)^k.
 3. out_of_measure: if from every state not stopped branches of weight at least β each stop or lower a measure, the
    walk stops in t steps above the measure with weight at least β^t.
 4. target_of_kept, target_near_one: stopped at the target or where L ≥ R, with L ≥ 0 kept on average off the target
    and a way out for every R, the target has weight at least 1 - L x / R - (1 - η)^k after k m steps; so from every
    state, for every ε > 0, some R and some number of steps give the target weight at least 1 - ε.
 5. numWalk_nonneg, numWalk_sum: the one world's number walk has weights at least nought summing to one.
 6. kept_first: holding the second axis (holdPol 1), the distance of the first coordinate from any value P0 is kept on
    average wherever the coordinate is not P0. miss_zero: the quarter word's branches 16 to 31 from context 0 are
    misses.
 7. out_first: holding the second axis, from every state not stopped, branches of weight at least a third each reach
    P0, or lower 3 (|x - P0| - 1) + (2 - context).
 8. the_first_coordinate_reaches_any_value: holding the second axis, from every situation, for every value P0 and
    every ε > 0, some level R and number of steps give the walk stopped at P0 or at distance R weight at least
    1 - ε on P0.
note: This is steps W2 of the plan, on the weights numWalk names. Step W1, that a program of a helper's own acts
 leaves these weights, and steps W3 to W5 are not here. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_AWalkOnStatesItsExpectationStoppedWhereAConditionHoldsAndANumbersWalkInTheOneWorldTakingTheQuarterWordWhereAChoiceSaysAndTheXReadingElsewhere
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFOne.QuarterRaw APFOne.Walks

namespace APFOne.WalkThm

section Abstract

variable {X : Type} (W : Walk X) (stop : X → Bool)

theorem stopExp_zero (f : X → ℝ) : stopExp W stop f 0 = f := rfl

theorem stopExp_succ (f : X → ℝ) (k : ℕ) (x : X) :
    stopExp W stop f (k + 1) x =
      if stop x = true then f x else ∑ j, W.w x j * stopExp W stop f k (W.nx x j) := rfl

theorem stopExp_of_stop (f : X → ℝ) (x : X) (hx : stop x = true) (k : ℕ) : stopExp W stop f k x = f x := by
  cases k with
  | zero => rfl
  | succ k => rw [stopExp_succ, if_pos hx]

theorem stopExp_mono (hw : ∀ x j, 0 ≤ W.w x j) (f g : X → ℝ) (hfg : ∀ x, f x ≤ g x) (k : ℕ) (x : X) :
    stopExp W stop f k x ≤ stopExp W stop g k x := by
  induction k generalizing x with
  | zero => exact hfg x
  | succ k ih =>
    rw [stopExp_succ, stopExp_succ]
    split_ifs
    · exact hfg x
    · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _) (hw x j))

theorem stopExp_lin (a b : ℝ) (f g : X → ℝ) (k : ℕ) (x : X) :
    stopExp W stop (fun y => a * f y + b * g y) k x = a * stopExp W stop f k x + b * stopExp W stop g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [stopExp_succ, stopExp_succ, stopExp_succ]
    split_ifs
    · rfl
    · simp only [ih, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl (fun j _ => by ring)

theorem stopExp_const (hw1 : ∀ x, stop x = false → ∑ j, W.w x j = 1) (c : ℝ) (k : ℕ) (x : X) :
    stopExp W stop (fun _ => c) k x = c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [stopExp_succ]
    split_ifs with h
    · rfl
    · simp only [ih]
      rw [← Finset.sum_mul, hw1 x (by simpa using h), one_mul]

theorem stopExp_super (L : X → ℝ) (hL : ∀ x, stop x = false → ∑ j, W.w x j * L (W.nx x j) ≤ L x)
    (hw : ∀ x j, 0 ≤ W.w x j) (k : ℕ) (x : X) : stopExp W stop L k x ≤ L x := by
  induction k generalizing x with
  | zero => exact le_refl _
  | succ k ih =>
    rw [stopExp_succ]
    split_ifs with h
    · exact le_refl _
    · exact (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _) (hw x j))).trans
        (hL x (by simpa using h))

theorem stopExp_add (f : X → ℝ) (a b : ℕ) (x : X) :
    stopExp W stop f (a + b) x = stopExp W stop (stopExp W stop f b) a x := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, stopExp_succ, stopExp_succ]
    split_ifs with h
    · exact (stopExp_of_stop W stop f x h b).symm
    · simp only [ih]

/-- **Not stopped after many rounds.** If from every state not stopped the walk stops in at most `m` steps with weight at
least `η`, then after `k · m` steps the weight not stopped is at most `(1 - η)^k`. -/
theorem notStopped_pow (hw : ∀ x j, 0 ≤ W.w x j) (hw1 : ∀ x, stop x = false → ∑ j, W.w x j = 1)
    (m : ℕ) (η : ℝ) (hη1 : η ≤ 1)
    (hex : ∀ x, stop x = false → η ≤ stopExp W stop (ind stop) m x) (k : ℕ) (x : X) :
    stopExp W stop (ind (fun y => !stop y)) (k * m) x ≤ (1 - η) ^ k := by
  have hsplit : ∀ j (y : X), stopExp W stop (ind (fun y => !stop y)) j y = 1 - stopExp W stop (ind stop) j y := by
    intro j y
    have e := stopExp_lin W stop 1 (-1) (fun _ => (1 : ℝ)) (ind stop) j y
    rw [stopExp_const W stop hw1] at e
    have : (fun z => (1 : ℝ) * (fun _ => (1 : ℝ)) z + (-1) * ind stop z) = ind (fun y => !stop y) := by
      funext z; unfold ind; cases h : stop z <;> simp [h]
    rw [this] at e; rw [e]; ring
  have hm : ∀ y, stopExp W stop (ind (fun y => !stop y)) m y ≤ (1 - η) * ind (fun y => !stop y) y := by
    intro y
    cases hy : stop y with
    | true =>
      rw [stopExp_of_stop W stop _ y hy]; unfold ind; simp [hy]
    | false =>
      rw [hsplit, show ind (fun y => !stop y) y = 1 by simp [ind, hy], mul_one]; linarith [hex y hy]
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_mul, pow_zero]; show ind (fun y => !stop y) x ≤ 1; unfold ind; split_ifs <;> norm_num
  | succ k ih =>
    rw [show (k + 1) * m = k * m + m by ring, stopExp_add]
    have h1 := stopExp_mono W stop hw _ _ hm (k * m) x
    have h2 := stopExp_lin W stop (1 - η) 0 (ind (fun y => !stop y)) (fun _ => 0) (k * m) x
    simp only [zero_mul, add_zero] at h2
    rw [h2] at h1
    have hη0 : 0 ≤ 1 - η := by linarith
    calc _ ≤ (1 - η) * stopExp W stop (ind (fun y => !stop y)) (k * m) x := h1
      _ ≤ (1 - η) * (1 - η) ^ k := mul_le_mul_of_nonneg_left (ih x) hη0
      _ = (1 - η) ^ (k + 1) := by ring

/-- **A function kept on average, and a way out, give the target.** Stop where the target holds or `L` has reached
`R`. If `L ≥ 0` is kept on average away from the target, and from every state not stopped the walk stops in at most `m`
steps with weight at least `η`, then after `k · m` steps the target has weight at least `1 - L x / R - (1 - η)^k`. -/
theorem target_of_kept (hw : ∀ x j, 0 ≤ W.w x j) (hw1 : ∀ x, ∑ j, W.w x j = 1) (good : X → Bool) (L : X → ℝ)
    (hL0 : ∀ x, 0 ≤ L x) (hsup : ∀ x, good x = false → ∑ j, W.w x j * L (W.nx x j) ≤ L x)
    (R : ℝ) (hR : 0 < R) (m : ℕ) (η : ℝ) (hη1 : η ≤ 1)
    (hex : ∀ x, (good x || decide (R ≤ L x)) = false →
      η ≤ stopExp W (fun y => good y || decide (R ≤ L y)) (ind (fun y => good y || decide (R ≤ L y))) m x)
    (k : ℕ) (x : X) :
    1 - L x / R - (1 - η) ^ k ≤ stopExp W (fun y => good y || decide (R ≤ L y)) (ind good) (k * m) x := by
  set st : X → Bool := fun y => good y || decide (R ≤ L y) with hst
  have hpt : ∀ y, (fun _ => (1 : ℝ)) y ≤
      (fun y => 1 * ind good y + 1 * ((1 / R) * L y + 1 * ind (fun y => !st y) y)) y := by
    intro y
    simp only [ind, one_mul]
    cases hg : good y
    · by_cases hRL : R ≤ L y
      · have hs : st y = true := by simp [hst, hg, hRL]
        simp only [hs, Bool.not_true, Bool.false_eq_true, if_false, add_zero]
        have : 1 ≤ 1 / R * L y := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hR]; linarith
        linarith
      · have hs : st y = false := by simp [hst, hg, hRL]
        simp only [hs, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        have : 0 ≤ 1 / R * L y := mul_nonneg (by positivity) (hL0 y)
        linarith
    · simp only [if_true]
      have : 0 ≤ 1 / R * L y := mul_nonneg (by positivity) (hL0 y)
      split_ifs <;> linarith
  have hm := stopExp_mono W st hw _ _ hpt (k * m) x
  rw [stopExp_const W st (fun y _ => hw1 y), stopExp_lin, stopExp_lin] at hm
  have hsup' : stopExp W st L (k * m) x ≤ L x :=
    stopExp_super W st L (fun y hy => hsup y (by simp [hst] at hy; exact hy.1)) hw (k * m) x
  have hns := notStopped_pow W st hw (fun y _ => hw1 y) m η hη1 hex k x
  have : L x / R = 1 / R * L x := by ring
  rw [this]
  have hR' : 0 ≤ 1 / R := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsup' hR']

/-- **As near one as asked.** If for every level `R` the walk stopped at the target or at `R` has a way out, then from
every state, for every `ε > 0`, some level and some number of steps give the target weight at least `1 - ε`. -/
theorem target_near_one (hw : ∀ x j, 0 ≤ W.w x j) (hw1 : ∀ x, ∑ j, W.w x j = 1) (good : X → Bool) (L : X → ℝ)
    (hL0 : ∀ x, 0 ≤ L x) (hsup : ∀ x, good x = false → ∑ j, W.w x j * L (W.nx x j) ≤ L x)
    (hout : ∀ R : ℝ, 0 < R → ∃ (m : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧ ∀ x, (good x || decide (R ≤ L x)) = false →
      η ≤ stopExp W (fun y => good y || decide (R ≤ L y)) (ind (fun y => good y || decide (R ≤ L y))) m x)
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℝ) (n : ℕ), 1 - ε ≤ stopExp W (fun y => good y || decide (R ≤ L y)) (ind good) n x := by
  set R : ℝ := 2 * L x / ε + 1 with hRdef
  have hR : 0 < R := by have := hL0 x; positivity
  obtain ⟨m, η, hη0, hη1, hex⟩ := hout R hR
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by positivity) (show 1 - η < 1 by linarith)
  refine ⟨R, k * m, ?_⟩
  have h := target_of_kept W hw hw1 good L hL0 hsup R hR m η hη1 hex k x
  have hLR : L x / R ≤ ε / 2 := by
    rw [div_le_iff₀ hR, hRdef]
    have := hL0 x
    rw [mul_add, mul_one, show ε / 2 * (2 * L x / ε) = L x by field_simp]
    linarith
  linarith

theorem stopExp_nonneg (hw : ∀ x j, 0 ≤ W.w x j) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) (x : X) :
    0 ≤ stopExp W stop f k x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [stopExp_succ]
    split_ifs
    · exact hf x
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw x j) (ih _))

/-- **A way out by a measure.** If from every state not stopped some branches of weight at least `β` each stop or
lower a measure `μ`, then from every state not stopped, in any `t` steps above its measure, the walk stops with
weight at least `β ^ t`. -/
theorem out_of_measure (hw : ∀ x j, 0 ≤ W.w x j) (μ : X → ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hS : ∀ x, stop x = false → ∃ S : Finset (Fin (W.n x)), β ≤ ∑ j ∈ S, W.w x j ∧
      ∀ j ∈ S, stop (W.nx x j) = true ∨ μ (W.nx x j) < μ x) :
    ∀ (t : ℕ) (x : X), stop x = false → μ x < t → β ^ t ≤ stopExp W stop (ind stop) t x := by
  have hind : ∀ y, 0 ≤ ind stop y := fun y => by unfold ind; split_ifs <;> norm_num
  intro t
  induction t with
  | zero => intro x _ h; omega
  | succ t ih =>
    intro x hx hμ
    obtain ⟨S, hSw, hSj⟩ := hS x hx
    rw [stopExp_succ, if_neg (by simp [hx])]
    have hj : ∀ j ∈ S, β ^ t ≤ stopExp W stop (ind stop) t (W.nx x j) := by
      intro j hjS
      cases hn : stop (W.nx x j) with
      | true =>
        rw [stopExp_of_stop W stop _ _ hn]; simp only [ind, hn, if_true]; exact pow_le_one₀ hβ0 hβ1
      | false =>
        rcases hSj j hjS with h | h
        · rw [hn] at h; exact absurd h (by simp)
        · exact ih _ hn (by omega)
    calc β ^ (t + 1) = β * β ^ t := by ring
      _ ≤ (∑ j ∈ S, W.w x j) * β ^ t := mul_le_mul_of_nonneg_right hSw (pow_nonneg hβ0 t)
      _ = ∑ j ∈ S, W.w x j * β ^ t := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ S, W.w x j * stopExp W stop (ind stop) t (W.nx x j) :=
          Finset.sum_le_sum (fun j hjS => mul_le_mul_of_nonneg_left (hj j hjS) (hw x j))
      _ ≤ ∑ j, W.w x j * stopExp W stop (ind stop) t (W.nx x j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun j _ _ => mul_nonneg (hw x j) (stopExp_nonneg W stop hw _ hind t _))

end Abstract

section TheOneWorld

set_option linter.unusedSimpArgs false in
theorem kept_first (P0 : ℤ) (b : Bool) (c : Fin 3) (p : V3) (hd : p.x ≠ P0) :
    ∑ j : Fin 32, (numWalk (holdPol 1)).w (b, c, p) j *
      |((((numWalk (holdPol 1)).nx (b, c, p) j).2.2.x - P0 : ℤ) : ℝ)| = |((p.x - P0 : ℤ) : ℝ)| := by
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, P0 = p.x - d := ⟨p.x - P0, by ring⟩
  have hd' : d ≠ 0 := by omega
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases lt_or_gt_of_ne hd' with h | h
  · have h' : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    have e1 : |(-1 : ℝ) + d| = 1 - d := by rw [abs_of_neg (by linarith)]; ring
    have e2 : |(1 : ℝ) + d| = -1 - d := by rw [abs_of_nonpos (by linarith)]; ring
    have e3 : |(d : ℝ)| = -d := abs_of_neg (by linarith)
    have e4 : |(d : ℝ) - 1| = 1 - d := by rw [abs_of_neg (by linarith)]; ring
    have e5 : |(d : ℝ) + 1| = -1 - d := by rw [abs_of_nonpos (by linarith)]; ring
    have e6 : |(d : ℝ) + -1| = 1 - d := by rw [abs_of_neg (by linarith)]; ring
    rcases hc with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_succ, numWalk, holdPol, quarterNext, qwBranch, APFOne.TubeForm.vadd, ahead, behind,
        e1, e2, e3, e4, e5, e6] <;> ring
  · have h' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have e1 : |(-1 : ℝ) + d| = -1 + d := abs_of_nonneg (by linarith)
    have e2 : |(1 : ℝ) + d| = 1 + d := abs_of_nonneg (by linarith)
    have e3 : |(d : ℝ)| = d := abs_of_pos (by linarith)
    have e4 : |(d : ℝ) - 1| = d - 1 := abs_of_nonneg (by linarith)
    have e5 : |(d : ℝ) + 1| = d + 1 := abs_of_nonneg (by linarith)
    have e6 : |(d : ℝ) + -1| = d + -1 := abs_of_nonneg (by linarith)
    rcases hc with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_succ, numWalk, holdPol, quarterNext, qwBranch, APFOne.TubeForm.vadd, ahead, behind,
        e1, e2, e3, e4, e5, e6] <;> ring

theorem miss_zero (j : Fin 32) (hj : 16 ≤ j.val) : (qwBranch 0 j).1 = false := by
  revert j; decide

theorem out_first (P0 : ℤ) (R : ℝ) (x : Sit)
    (hx : (decide (x.2.2.x = P0) || decide (R ≤ |((x.2.2.x - P0 : ℤ) : ℝ)|)) = false) :
    ∃ S : Finset (Fin 32), (1 / 3 : ℝ) ≤ ∑ j ∈ S, (numWalk (holdPol 1)).w x j ∧
      ∀ j ∈ S, (decide (((numWalk (holdPol 1)).nx x j).2.2.x = P0) ||
        decide (R ≤ |((((numWalk (holdPol 1)).nx x j).2.2.x - P0 : ℤ) : ℝ)|)) = true ∨
        3 * ((((numWalk (holdPol 1)).nx x j).2.2.x - P0).natAbs - 1) + (2 - ((numWalk (holdPol 1)).nx x j).2.1.val)
          < 3 * ((x.2.2.x - P0).natAbs - 1) + (2 - x.2.1.val) := by
  obtain ⟨b, c, p⟩ := x
  have hne : p.x ≠ P0 := by
    intro h; simp [h] at hx
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · refine ⟨Finset.univ.filter (fun j : Fin 32 => 16 ≤ j.val), ?_, ?_⟩
    · simp [Finset.sum_filter, Fin.sum_univ_succ, numWalk, holdPol]; norm_num
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      right
      have hq : (numWalk (holdPol 1)).nx (b, 0, p) j = (!b, 1, p) := by
        simp only [numWalk, holdPol]
        rw [if_pos (show decide ((0 : Fin 3) = 1 + 2) = true from rfl)]
        unfold quarterNext
        rw [if_neg (by rw [miss_zero j hj]; decide)]
        rfl
      rw [hq]
      simp
  · refine ⟨{0, 1}, ?_, ?_⟩
    · simp [numWalk, holdPol]; norm_num
    · intro j hj
      right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [numWalk, holdPol, ahead, behind]
  · rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨{0}, ?_, ?_⟩
      · simp [numWalk, holdPol]; norm_num
      · intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        simp [numWalk, holdPol, ahead]
        omega
    · refine ⟨{1}, ?_, ?_⟩
      · simp [numWalk, holdPol]; norm_num
      · intro j hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        simp [numWalk, holdPol, behind]
        omega


theorem numWalk_nonneg (pol : Sit → Bool) (x : Sit) (j : Fin 32) : 0 ≤ (numWalk pol).w x j := by
  simp only [numWalk]
  split_ifs <;> norm_num

theorem numWalk_sum (pol : Sit → Bool) (x : Sit) : ∑ j : Fin 32, (numWalk pol).w x j = 1 := by
  simp only [numWalk]
  split_ifs <;> simp [Fin.sum_univ_succ] <;> norm_num

/-- **Holding the second axis, a number's first coordinate reaches any value.** From every situation, for every
value `P0` and every `ε > 0`, the walk that keeps the second axis, stopped at `P0` or at distance `R`, puts weight at
least `1 - ε` on `P0` after some number of steps. -/
theorem the_first_coordinate_reaches_any_value (P0 : ℤ) (x : Sit) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℝ) (n : ℕ), 1 - ε ≤ stopExp (numWalk (holdPol 1))
      (fun y => decide (y.2.2.x = P0) || decide (R ≤ |((y.2.2.x - P0 : ℤ) : ℝ)|))
      (ind (fun y => decide (y.2.2.x = P0))) n x := by
  refine target_near_one (numWalk (holdPol 1)) (numWalk_nonneg _) (numWalk_sum _) (fun y => decide (y.2.2.x = P0))
    (fun y => |((y.2.2.x - P0 : ℤ) : ℝ)|) (fun y => abs_nonneg _) ?_ ?_ x ε hε
  · intro y hy
    obtain ⟨b, c, p⟩ := y
    have hne : p.x ≠ P0 := by simpa using hy
    exact le_of_eq (kept_first P0 b c p hne)
  · intro R hR
    set m : ℕ := 3 * ⌈R⌉₊ + 3 with hm
    refine ⟨m, (1 / 3 : ℝ) ^ m, by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
    intro y hy
    refine out_of_measure (numWalk (holdPol 1)) _ (numWalk_nonneg _)
      (fun z => 3 * ((z.2.2.x - P0).natAbs - 1) + (2 - z.2.1.val)) (1 / 3) (by norm_num) (by norm_num)
      (fun z hz => out_first P0 R z hz) m y hy ?_
    have hlt : |((y.2.2.x - P0 : ℤ) : ℝ)| < R := by
      have h2 := hy
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h2
      exact h2.2
    have hc : ((y.2.2.x - P0).natAbs : ℝ) < ⌈R⌉₊ := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact lt_of_lt_of_le hlt (Nat.le_ceil R)
    have hc' : (y.2.2.x - P0).natAbs < ⌈R⌉₊ := by exact_mod_cast hc
    have hv : y.2.1.val < 3 := y.2.1.isLt
    omega

end TheOneWorld

end APFOne.WalkThm
