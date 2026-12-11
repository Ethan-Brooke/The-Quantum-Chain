/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_the_circle_from_one_gate_a_tally_of_three_held_ways_against_its_mirror_turns_by_a_gate_of_infinite_order_whose_bounded_orbit_acts_effectively_and_comes_near_every_point
title: The circle from one gate. A tally of three held ways, against its mirror, turns by a gate of infinite order;
 its bounded orbit acts effectively and comes near every point of the circle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 17:53 Pacific: "proceed as advsed, lets also do the
 supplements other two asks". A direction; not a ruling. Record 105 (3 December): the Supplement's finite route to
 the circle is left open; its three asks are one exact gate of infinite order, a bounded normalized orbit, and
 effectivity; nothing in the six fixes the number a record-free loop carries. The Paper 5 Supplement v7.33, lines
 3551 to 3562 (sha256 begins 31281a16), read today on the author's computer: "One exact infinite-order gate, a
 bounded normalized orbit, and effectivity close the effective holonomy image to the full circle", by the
 codebank's check_T_one_gate_dense_held_circle (apf/irrational_gate_holonomy.py, sha256 begins c4723799), which
 consumes three standard facts as named imports. Record 118 (call 22): numbers compose along a way, associatively,
 with one the number of no turn. Sib's page of 4 December 13:30: the walk out and the walk back at a tie; the turn
 of one path against the other is the walk out against its mirror; a tally of three held ways carries it. Pass
 364 (row 360): the import is one family of contexts with room without bound. Imported: Mathlib's Gaussian
 integers, the circle in the complex plane, and the density of an irrational rotation.
status: PROVED. No definition is added. Statements 1 to 4 are said of numbers that compose along runs. Statements 5
 to 8 and 17 are said of the grid's numbers and tallies. Statements 9 to 16 are said of Gaussian integers and the
 complex circle; statement 5 ties them to the grid's product on one heading.
statement: in words.
 1. A run's number is fixed by its links' numbers: numberings that compose along runs and agree on links agree.
 2. The grid's weight of a product is the product of the weights.
 3. A number of weight one, squared twice, is the number of no turn.
 4. So with every link of weight one, every run's number has weight one and comes back in four.
 5. On one heading the grid's product is the product of whole complex numbers.
 6. A tally of one or two held ways on one heading has its number on the eight lines.
 7. On the eight lines a number's fourth power is its mirror's: its turn against its mirror comes back in four.
 8. A tally of three held ways, two of one and one of another, has the number one and three, off the eight lines.
 9. The gate never comes back: no power of one and three, past the first, is a whole multiple of the same power
    of its mirror, one less three.
 10. The same for two and one, against two less one.
 11. One exact gate: the turn of one and three against its mirror is a point of the circle with parts minus four
    fifths and three fifths.
 12. It has infinite order.
 13. A bounded normalized orbit: turned by any whole power of it, forward or back, every number keeps its size.
    In whole numbers: the weight of the gate's power times a number is ten to that power times its weight.
 14. Effectivity: distinct counts give distinct turns, and they act distinctly on every number but nought.
 15. The circle: the whole powers of the turn are dense in the circle.
 16. So for every point of the circle and every size, some whole power of the turn is nearer than that size.
 17. A tally of at most so many held ways has each part of its number at most that many.
 18. So no room of a fixed size holds every count of the gate.
note: What it shows. With links of weight one a loop carries only quarter turns (4), and a tally of one or two
 ways on a heading turns against its mirror only by quarter turns (6, 7): that is why the spine stopped at record
 105. A tally of three held ways is the first that does not (8, 9). Its turn against its mirror is the
 Supplement's one exact gate of infinite order (11, 12); its orbit both ways is bounded once normalized by the
 size (13); it acts effectively (14); and its powers come near every point of the circle (15, 16). The closure
 step, which the codebank imports by name, is proved here from Mathlib. To hold every count of the gate as a tally,
 contexts need room without bound (17, 18), as pass 364 found. WHAT IT DOES NOT SHOW. That a loop carries the
 number of the tally it walks: by statement 1 a loop's number is its links' product, and what fixes a link's
 number is still open, as record 105 left it. That a loop's turn is its number against its mirror: that is the
 reading of the walk out and back at a tie, by hand. That a context with room for three held ways is on the
 chain: record 106 left the chain with call 21. That the family of contexts has room without bound. That the
 gate is physically realized, or that this circle is the far end's. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

set_option autoImplicit false

namespace APFPaper5.TheCircle

open APFPaper6.TurnRule3 APFSib.UnitWays APFMark.Inside Complex

/-- **1. A run's number is fixed by its links' numbers.** Two numberings that compose along a run by one product,
with one number for the empty run, and that agree on every link, agree on every run. -/
theorem a_runs_number_is_fixed_by_its_links_numbers {L N : Type*} (m : N → N → N) (e : N)
    (num num' : List L → N) (h0 : num [] = e) (h0' : num' [] = e)
    (hc : ∀ h w, num (h :: w) = m (num [h]) (num w)) (hc' : ∀ h w, num' (h :: w) = m (num' [h]) (num' w))
    (hl : ∀ h, num [h] = num' [h]) : ∀ w, num w = num' w := by
  intro w
  induction w with
  | nil => rw [h0, h0']
  | cons h w ih => rw [hc, hc', hl, ih]

/-- **2. The grid's weight is multiplied by the weight of the factor.** -/
theorem the_weight_of_a_product_is_the_product_of_the_weights (p q : Num4) :
    weight (qmul p q) = weight p * weight q := by
  simp only [weight, qmul]
  ring

/-- **3. A number of weight one, squared twice, is the number of no turn.** -/
theorem a_number_of_weight_one_comes_back_in_four (q : Num4) (hq : weight q = 1) :
    qmul (qmul q q) (qmul q q) = ⟨1, 0, 0, 0⟩ := by
  obtain ⟨r, x, y, z⟩ := q
  simp only [weight] at hq
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  obtain ⟨hr1, hr2⟩ := hr
  interval_cases r
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    simp [qmul]
  · have hs : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by linarith
    simp only [qmul, Num4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hs]
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    simp [qmul]

/-- **4. With every link of weight one, every run's number has weight one and comes back in four.** So loops of
such links carry only the quarter turns. -/
theorem with_links_of_weight_one_every_runs_number_comes_back_in_four {L : Type*} (num : List L → Num4)
    (h0 : num [] = ⟨1, 0, 0, 0⟩) (hc : ∀ h w, num (h :: w) = qmul (num [h]) (num w))
    (hl : ∀ h, weight (num [h]) = 1) :
    ∀ w, weight (num w) = 1 ∧ qmul (qmul (num w) (num w)) (qmul (num w) (num w)) = ⟨1, 0, 0, 0⟩ := by
  have hw : ∀ w, weight (num w) = 1 := by
    intro w
    induction w with
    | nil => rw [h0]; simp [weight]
    | cons h w ih => rw [hc, the_weight_of_a_product_is_the_product_of_the_weights, hl, ih, one_mul]
  exact fun w => ⟨hw w, a_number_of_weight_one_comes_back_in_four _ (hw w)⟩

/-- **5. On one heading the grid's product is the product of whole complex numbers.** -/
theorem on_one_heading_the_grids_product_is_the_gaussian_product (a b c d : ℤ) :
    qmul ⟨a, b, 0, 0⟩ ⟨c, d, 0, 0⟩ =
      ⟨((⟨a, b⟩ : GaussianInt) * ⟨c, d⟩).re, ((⟨a, b⟩ : GaussianInt) * ⟨c, d⟩).im, 0, 0⟩ := by
  simp only [qmul, Zsqrtd.re_mul, Zsqrtd.im_mul, Num4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **6. Room: a tally of one or two held ways on one heading has its number on the eight lines.** -/
theorem a_tally_of_one_or_two_ways_on_one_heading_has_its_number_on_the_eight_lines :
    ∀ w w' : UWay, w.1 = true → w'.1 = true →
      ((numT (single w)).r = (numT (single w)).x ∨ (numT (single w)).r = -(numT (single w)).x) ∧
      ((numT (fun v => single w v + single w' v)).r = 0 ∨ (numT (fun v => single w v + single w' v)).x = 0 ∨
        (numT (fun v => single w v + single w' v)).r = (numT (fun v => single w v + single w' v)).x ∨
        (numT (fun v => single w v + single w' v)).r = -(numT (fun v => single w v + single w' v)).x) := by
  decide

/-- **7. On the eight lines a number's fourth power is its mirror's: its turn against its mirror comes back in
four.** -/
theorem on_the_eight_lines_a_numbers_turn_against_its_mirror_comes_back_in_four (a : ℤ) :
    (⟨a, 0⟩ : GaussianInt) ^ 4 = (⟨a, -0⟩ : GaussianInt) ^ 4 ∧
      (⟨0, a⟩ : GaussianInt) ^ 4 = (⟨0, -a⟩ : GaussianInt) ^ 4 ∧
      (⟨a, a⟩ : GaussianInt) ^ 4 = (⟨a, -a⟩ : GaussianInt) ^ 4 ∧
      (⟨a, -a⟩ : GaussianInt) ^ 4 = (⟨a, a⟩ : GaussianInt) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- **8. A tally of three held ways on one heading has the number one and three, off the eight lines.** -/
theorem a_tally_of_three_held_ways_has_the_number_one_and_three_off_the_eight_lines :
    numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v) = ⟨1, 3, 0, 0⟩ ∧
      (∑ v, (2 * single (true, false, false) v + single (true, true, false) v)) = 3 := by
  constructor
  · ext <;> decide
  · decide

/-- **9. The gate never comes back.** No power of one and three, past the first, is a whole multiple of the same
power of its mirror, one less three. So the turn of the one against the other never comes back, not as it was,
nor turned by any quarter turn, nor at any scale. -/
theorem the_gate_one_and_three_never_comes_back (n : ℕ) (hn : 1 ≤ n) (c : GaussianInt) :
    (⟨1, 3⟩ : GaussianInt) ^ n ≠ c * (⟨1, -3⟩ : GaussianInt) ^ n := by
  intro h
  have h2 := congrArg (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩) h
  simp only [map_pow, map_mul, Zsqrtd.lift_apply_apply] at h2
  have e1 : ((1 : ℤ) : ZMod 5) + ((3 : ℤ) : ZMod 5) * 2 = 2 := by decide
  have e2 : ((1 : ℤ) : ZMod 5) + ((-3 : ℤ) : ZMod 5) * 2 = 0 := by decide
  rw [e1, e2, zero_pow (by omega), mul_zero] at h2
  have h6 : (2 : ZMod 5) ^ n * 3 ^ n = 1 := by
    rw [← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow]
  rw [h2, zero_mul] at h6
  exact absurd h6 (by decide)

/-- **10. The same for two and one,** Sib's gate of 4 December. -/
theorem the_gate_two_and_one_never_comes_back (n : ℕ) (hn : 1 ≤ n) (c : GaussianInt) :
    (⟨2, 1⟩ : GaussianInt) ^ n ≠ c * (⟨2, -1⟩ : GaussianInt) ^ n := by
  intro h
  have h2 := congrArg (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩) h
  simp only [map_pow, map_mul, Zsqrtd.lift_apply_apply] at h2
  have e1 : ((2 : ℤ) : ZMod 5) + ((1 : ℤ) : ZMod 5) * 2 = 4 := by decide
  have e2 : ((2 : ℤ) : ZMod 5) + ((-1 : ℤ) : ZMod 5) * 2 = 0 := by decide
  rw [e1, e2, zero_pow (by omega), mul_zero] at h2
  have h6 : (4 : ZMod 5) ^ n * 4 ^ n = 1 := by
    rw [← mul_pow, show (4 : ZMod 5) * 4 = 1 by decide, one_pow]
  rw [h2, zero_mul] at h6
  exact absurd h6 (by decide)

/-- **11. The turn of the gate is a point of the circle, exact, with parts minus four fifths and three fifths.** -/
theorem the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths :
    ∃ T : Circle, (T : ℂ) * (1 - 3 * I) = 1 + 3 * I ∧ (T : ℂ) = ⟨-4 / 5, 3 / 5⟩ := by
  have hz : (1 - 3 * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  refine ⟨Circle.ofConjDivSelf (1 - 3 * I) hz, ?_, ?_⟩
  · simp only [Circle.ofConjDivSelf_coe]
    rw [div_mul_cancel₀ _ hz]
    apply Complex.ext <;> simp
  · simp only [Circle.ofConjDivSelf_coe]
    rw [div_eq_iff hz]
    apply Complex.ext <;> simp <;> norm_num

/-- **12. The turn has infinite order: no power of it but the nought-th is the number of no turn.** -/
theorem the_turn_of_the_gate_has_infinite_order (T : Circle) (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I)
    (n : ℤ) (hn : n ≠ 0) : T ^ n ≠ 1 := by
  have key : ∀ k : ℕ, 1 ≤ k → T ^ k ≠ 1 := by
    intro k hk hTk
    have hc : ((T : ℂ) ^ k) * (1 - 3 * I) ^ k = (1 + 3 * I) ^ k := by rw [← mul_pow, hT]
    rw [show ((T : ℂ) ^ k) = ((T ^ k : Circle) : ℂ) by simp, hTk] at hc
    simp only [Circle.coe_one, one_mul] at hc
    have h1 : ((⟨1, 3⟩ : GaussianInt) : ℂ) = 1 + 3 * I := by simp [GaussianInt.toComplex_def']
    have h2 : ((⟨1, -3⟩ : GaussianInt) : ℂ) = 1 - 3 * I := by
      simp [GaussianInt.toComplex_def']; ring
    have hg : (⟨1, 3⟩ : GaussianInt) ^ k = 1 * (⟨1, -3⟩ : GaussianInt) ^ k := by
      apply GaussianInt.toComplex_injective
      simp only [map_pow, one_mul, h1, h2]
      exact hc.symm
    exact the_gate_one_and_three_never_comes_back k hk 1 hg
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    have : 1 ≤ n.natAbs := by omega
    simpa using key _ this
  · rw [h, zpow_neg, inv_ne_one]
    have : 1 ≤ n.natAbs := by omega
    simpa using key _ this

/-- **13. The bounded normalized orbit.** Turned by any whole power of the gate's turn, forward or back, a number
keeps its size: the two-sided orbit of every number lies on its own circle. In whole numbers, with no division: the
weight of the gate's power times a number is ten to that power times the number's weight. -/
theorem the_two_sided_orbit_of_every_number_keeps_its_size (T : Circle) (n : ℤ) (z : ℂ) :
    ‖(T : ℂ) ^ n * z‖ = ‖z‖ ∧ ∀ (k : ℕ) (q : GaussianInt),
      Zsqrtd.norm ((⟨1, 3⟩ : GaussianInt) ^ k * q) = 10 ^ k * Zsqrtd.norm q ∧
      Zsqrtd.norm ((⟨1, -3⟩ : GaussianInt) ^ k * q) = 10 ^ k * Zsqrtd.norm q := by
  have hp : ∀ (g : GaussianInt) (k : ℕ), Zsqrtd.norm (g ^ k) = Zsqrtd.norm g ^ k := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  refine ⟨by rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul], fun k q => ⟨?_, ?_⟩⟩
  · rw [Zsqrtd.norm_mul, hp]
    norm_num [Zsqrtd.norm_def]
  · rw [Zsqrtd.norm_mul, hp]
    norm_num [Zsqrtd.norm_def]

/-- **14. Effectivity.** Distinct counts give distinct turns, and they act distinctly on every number but nought. -/
theorem distinct_counts_give_distinct_turns_and_act_distinctly_on_every_number_but_nought (T : Circle)
    (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I) (m n : ℤ) (hmn : m ≠ n) (z : ℂ) (hz : z ≠ 0) :
    T ^ m ≠ T ^ n ∧ (T : ℂ) ^ m * z ≠ (T : ℂ) ^ n * z := by
  have h1 : T ^ m ≠ T ^ n := by
    intro h
    apply the_turn_of_the_gate_has_infinite_order T hT (m - n) (sub_ne_zero.mpr hmn)
    rw [zpow_sub, h, mul_inv_cancel]
  refine ⟨h1, fun h => h1 ?_⟩
  have h2 : (T : ℂ) ^ m = (T : ℂ) ^ n := mul_right_cancel₀ hz h
  apply Subtype.ext
  simpa using h2

/-- **15. The circle: the gate's turn and its reverse, taken any whole number of times, come near every point of
the circle.** The closure step is proved here from Mathlib, not imported by name. -/
theorem the_whole_powers_of_the_gates_turn_are_dense_in_the_circle (T : Circle)
    (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I) : DenseRange (fun n : ℤ => T ^ n) := by
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hsurj : Function.Surjective (AddCircle.toCircle (T := 2 * Real.pi)) := by
    intro w
    obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle h2π).surjective w
    exact ⟨a, by rw [← AddCircle.homeomorphCircle_apply h2π]; exact ha⟩
  obtain ⟨a, ha⟩ := hsurj T
  have hord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro k hk hka
    apply the_turn_of_the_gate_has_infinite_order T hT (k : ℤ) (by exact_mod_cast hk.ne')
    rw [zpow_natCast, ← ha, ← AddCircle.toCircle_nsmul, hka, AddCircle.toCircle_zero]
  have hd : DenseRange (fun n : ℤ => n • a) := AddCircle.denseRange_zsmul_iff.mpr hord
  have hfun : (fun n : ℤ => T ^ n) = AddCircle.toCircle ∘ (fun n : ℤ => n • a) := by
    funext n
    simp only [Function.comp_apply, AddCircle.toCircle_zsmul, ha]
  rw [hfun]
  exact hsurj.denseRange.comp hd AddCircle.continuous_toCircle

/-- **16. So every point of the circle is come near: for every point and every size, some whole power of the
gate's turn lies nearer to it than that size.** -/
theorem every_point_of_the_circle_is_come_near_by_a_whole_power_of_the_gates_turn (T : Circle)
    (hT : (T : ℂ) * (1 - 3 * I) = 1 + 3 * I) (w : Circle) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℤ, ‖(T : ℂ) ^ n - w‖ < ε := by
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (the_whole_powers_of_the_gates_turn_are_dense_in_the_circle T hT)
    w ε hε
  refine ⟨n, ?_⟩
  have h' : dist w (T ^ n) = ‖(w : ℂ) - (T : ℂ) ^ n‖ := by
    rw [← Circle.coe_zpow, ← Complex.dist_eq]
    rfl
  rw [h', norm_sub_rev] at hn
  exact hn

/-- **17. Room: a tally of at most so many held ways has each part of its number at most that many.** -/
theorem a_tallys_parts_are_at_most_the_ways_it_holds (n : Tally) (hn : ∀ v, 0 ≤ n v) :
    |(numT n).r| ≤ ∑ v, n v ∧ |(numT n).x| ≤ ∑ v, n v := by
  have hb : ∀ v : UWay, |(numU v).r| ≤ 1 ∧ |(numU v).x| ≤ 1 := by decide
  constructor
  · calc |(numT n).r| = |∑ v, n v * (numU v).r| := rfl
      _ ≤ ∑ v, |n v * (numU v).r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v, n v := Finset.sum_le_sum fun v _ => by
          rw [abs_mul, abs_of_nonneg (hn v)]
          exact mul_le_of_le_one_right (hn v) (hb v).1
  · calc |(numT n).x| = |∑ v, n v * (numU v).x| := rfl
      _ ≤ ∑ v, |n v * (numU v).x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v, n v := Finset.sum_le_sum fun v _ => by
          rw [abs_mul, abs_of_nonneg (hn v)]
          exact mul_le_of_le_one_right (hn v) (hb v).2

/-- **18. So no room of a fixed size holds every count of the gate.** For every number of ways, some power of one
and three is the number of no tally of at most that many held ways. -/
theorem no_fixed_room_holds_every_count_of_the_gate (N : ℕ) :
    ∃ k : ℕ, ∀ n : Tally, (∀ v, 0 ≤ n v) → ∑ v, n v ≤ N →
      ¬ ((numT n).r = ((⟨1, 3⟩ : GaussianInt) ^ k).re ∧ (numT n).x = ((⟨1, 3⟩ : GaussianInt) ^ k).im) := by
  refine ⟨2 * N + 1, fun n hn hN ⟨hr, hx⟩ => ?_⟩
  obtain ⟨br, bx⟩ := a_tallys_parts_are_at_most_the_ways_it_holds n hn
  have hp : ∀ (g : GaussianInt) (k : ℕ), Zsqrtd.norm (g ^ k) = Zsqrtd.norm g ^ k := by
    intro g k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]
  have hnorm : ((⟨1, 3⟩ : GaussianInt) ^ (2 * N + 1)).re ^ 2 + ((⟨1, 3⟩ : GaussianInt) ^ (2 * N + 1)).im ^ 2 =
      10 ^ (2 * N + 1) := by
    have := hp ⟨1, 3⟩ (2 * N + 1)
    rw [Zsqrtd.norm_def] at this
    norm_num [Zsqrtd.norm_def] at this
    linarith
  rw [← hr, ← hx] at hnorm
  have hNr : (numT n).r ^ 2 ≤ (N : ℤ) ^ 2 := by
    have : |(numT n).r| ≤ N := br.trans hN
    nlinarith [abs_nonneg (numT n).r, sq_abs (numT n).r]
  have hNx : (numT n).x ^ 2 ≤ (N : ℤ) ^ 2 := by
    have : |(numT n).x| ≤ N := bx.trans hN
    nlinarith [abs_nonneg (numT n).x, sq_abs (numT n).x]
  have hlt : (N : ℤ) < 10 ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 10)
  have h10 : (2 : ℤ) * (N : ℤ) ^ 2 < 10 ^ (2 * N + 1) := by
    have h0 : (0 : ℤ) ≤ N := by positivity
    have : (N : ℤ) ^ 2 < (10 ^ N) ^ 2 := by nlinarith
    rw [show (10 : ℤ) ^ (2 * N + 1) = 10 * (10 ^ N) ^ 2 by ring]
    nlinarith
  nlinarith

end APFPaper5.TheCircle
