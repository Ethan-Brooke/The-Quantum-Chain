/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_the_circle_on_the_chain_where_a_link_carries_three_held_ways_the_turns_runs_carry_come_near_every_point_of_the_circle_each_ruling_needed_and_all_met_together
title: The circle on the chain. Where a link carries three held ways, the turns runs carry come near every point
 of the circle; each ruling is needed, and all are met together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 18:50 Pacific: "yes yes yes, proceed as advised", to
 calls 28, 29 and 30 (record 121). Call 28: the number a link carries is the number of the ways it carries, added
 where they meet. Call 29: a loop's turn is its number against its mirror, the walk back; walking a link back
 carries the mirror of its number. Call 30: some context has room for three held ways (record 106). Call 22
 (record 118): numbers compose along a way, with one the number of no turn. Not ruled, by the advice taken: that
 every count a loop carries is held. Built on row 433 (the circle from one gate), statements 8, 11, 12 and 15.
status: PROVED. No definition is added. Statement 1 is the circle's end, with each hypothesis named by the ruling
 it states. Statements 3, 4, 5 and 7 leave one ruling out each. Statement 6 is a world.
statement: in words. A run is a list of hops; a hop walks a link, or walks it back.
 1. The circle's end. Where a run's number composes along the run with one for the empty run (call 22), walking
    a link back carries the mirror of its number (call 29), one link carries the number of a tally of three held
    ways (calls 28 and 30), and each run's turn is its number against its mirror (call 29), the turns that runs
    carry come near every point of the circle.
 2. A dense range in the circle lies in no closed set that misses a point.
 3. Without call 28, the end does not hold: links of number one give only the number of no turn.
 4. Without call 29's turn, the end does not hold: a link of three held ways, with every turn one.
 5. Without call 30, the end does not hold: a link of one held way, number one and one, gives only turns that
    come back in four.
 6. A world meets every hypothesis of the end together: one link of three held ways, a run's number the product
    of its hops' numbers, and each run's turn its number against its mirror.
 7. Without call 22, the end does not hold: where numbers do not compose along a run, one hop either way and
    every other run can give only three turns.
note: What it shows. The circle is on the chain, on rulings: calls 22, 28, 29 and 30. Each is needed (3, 4, 5, 7),
 and all are met together (6). The closure to the full circle is proved, not imported (row 433). Holding every
 count as a tally is not needed. WHAT IT DOES NOT SHOW. That the walk back's carrying the mirror is needed: by
 hand, the forward turns alone are dense as well; not typed. That this circle is the far end's. Which side a
 link's number multiplies from: on one heading it does not matter; past one axis it does (Sib, MSG 153), and it
 is not ruled. That calls 28 to 30 follow from the six inputs: they are rulings. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_the_circle_from_one_gate_a_tally_of_three_held_ways_against_its_mirror_turns_by_a_gate_of_infinite_order_whose_bounded_orbit_acts_effectively_and_comes_near_every_point

set_option autoImplicit false

namespace APFPaper5.TheCircleOnTheChain

open APFPaper6.TurnRule3 APFSib.UnitWays Complex APFPaper5.TheCircle

/-- **1. The circle's end.** Runs of hops along links: a hop walks a link (`true`) or walks it back (`false`).
Where a run's number composes along the run with one for the empty run (call 22), walking a link back carries
the mirror of its number (call 29), one link carries the number of a tally of three held ways (calls 28 and 30),
and each run's turn is its number against its mirror (call 29), the turns that runs carry come near every point
of the circle. -/
theorem where_a_link_carries_three_held_ways_the_turns_that_runs_carry_come_near_every_point_of_the_circle
    {L : Type*} (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (l₀ : L) (hlink : num [(l₀, true)] =
      ⟨(numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).r,
        (numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).x⟩)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn := by
  have h13 : num [(l₀, true)] = ⟨1, 3⟩ := by
    rw [hlink, (a_tally_of_three_held_ways_has_the_number_one_and_three_off_the_eight_lines).1]
  have hst : star (⟨1, 3⟩ : GaussianInt) = ⟨1, -3⟩ := rfl
  have hrep : ∀ (b : Bool) (n : ℕ), num (List.replicate n (l₀, b)) = num [(l₀, b)] ^ n := by
    intro b n
    induction n with
    | zero => simpa using hnil
    | succ n ih => rw [List.replicate_succ, hcons, ih, pow_succ, mul_comm]
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  have c13 : ((⟨1, 3⟩ : GaussianInt) : ℂ) = 1 + 3 * I := by simp [GaussianInt.toComplex_def']
  have c13' : ((⟨1, -3⟩ : GaussianInt) : ℂ) = 1 - 3 * I := by
    simp [GaussianInt.toComplex_def']; ring
  have hz1 : (1 - 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hz2 : (1 + 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hin : ∀ m : ℤ, T ^ m ∈ Set.range turn := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · refine ⟨List.replicate n (l₀, true), ?_⟩
      apply Subtype.ext
      have h1 := hturn (List.replicate n (l₀, true))
      rw [hrep, h13, star_pow, hst, map_pow, map_pow, c13, c13'] at h1
      have h2 : (T : ℂ) ^ n * (1 - 3 * I) ^ n = (1 + 3 * I) ^ n := by rw [← mul_pow, hT]
      have := mul_right_cancel₀ (pow_ne_zero n hz1) (h1.trans h2.symm)
      simpa using this
    · refine ⟨List.replicate n (l₀, false), ?_⟩
      apply Subtype.ext
      have h1 := hturn (List.replicate n (l₀, false))
      rw [hrep, hback, h13, star_pow, star_star, hst, map_pow, map_pow, c13, c13'] at h1
      have h2 : (T : ℂ) ^ n * (1 - 3 * I) ^ n = (1 + 3 * I) ^ n := by rw [← mul_pow, hT]
      have hTn : (T : ℂ) ^ n ≠ 0 := pow_ne_zero n (Circle.coe_ne_zero T)
      have h3 : ((T : ℂ) ^ n)⁻¹ * (1 + 3 * I) ^ n = (1 - 3 * I) ^ n := by
        rw [← h2, ← mul_assoc, inv_mul_cancel₀ hTn, one_mul]
      have := mul_right_cancel₀ (pow_ne_zero n hz2) (h1.trans h3.symm)
      simpa [zpow_neg] using this
  exact (the_whole_powers_of_the_gates_turn_are_dense_in_the_circle T hT).mono
    (by rintro _ ⟨m, rfl⟩; exact hin m)

/-- **2. A dense range in the circle lies in no closed set that misses a point.** -/
theorem a_dense_range_in_the_circle_lies_in_no_closed_set_that_misses_a_point {α : Type*} (f : α → Circle)
    (hf : DenseRange f) (S : Set Circle) (hS : IsClosed S) (hsub : Set.range f ⊆ S) (u : Circle) (hu : u ∉ S) :
    False := by
  have h1 : closure (Set.range f) ⊆ S := closure_minimal hsub hS
  rw [hf.closure_range] at h1
  exact hu (h1 (Set.mem_univ u))

/-- **3. Without call 28 the end does not hold.** A link whose number is not that of the ways it carries: every
number one, and every turn the number of no turn. -/
theorem the_circles_end_with_call_28_left_out_does_not_hold :
    ¬ ∀ (L : Type) (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle),
      num [] = 1 → (∀ h w, num (h :: w) = num [h] * num w) →
      (∀ l, num [(l, false)] = star (num [(l, true)])) →
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) →
      DenseRange turn := by
  intro h
  have hd := h Unit (fun _ => 1) (fun _ => 1) rfl (fun _ _ => (mul_one 1).symm) (fun _ => by simp)
    (fun _ => by simp)
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  refine a_dense_range_in_the_circle_lies_in_no_closed_set_that_misses_a_point _ hd {1} isClosed_singleton
    (by rintro _ ⟨w, rfl⟩; rfl) T ?_
  intro hT1
  exact the_turn_of_the_gate_has_infinite_order T hT 1 one_ne_zero (by simpa using hT1)

/-- **4. Without call 29 the end does not hold.** A link of three held ways, and every turn the number of no
turn. -/
theorem the_circles_end_with_call_29s_turn_left_out_does_not_hold :
    ¬ ∀ (L : Type) (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle),
      num [] = 1 → (∀ h w, num (h :: w) = num [h] * num w) →
      (∀ l, num [(l, false)] = star (num [(l, true)])) →
      (∀ l, num [(l, true)] =
        ⟨(numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).r,
          (numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).x⟩) →
      DenseRange turn := by
  intro h
  have h13 := (a_tally_of_three_held_ways_has_the_number_one_and_three_off_the_eight_lines).1
  have hd := h Unit (fun w => w.foldr (fun h acc => (if h.2 then ⟨1, 3⟩ else ⟨1, -3⟩) * acc) 1) (fun _ => 1) rfl
    (fun _ _ => by simp) (fun _ => by simp) (fun _ => by rw [h13]; simp)
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  refine a_dense_range_in_the_circle_lies_in_no_closed_set_that_misses_a_point _ hd {1} isClosed_singleton
    (by rintro _ ⟨w, rfl⟩; rfl) T ?_
  intro hT1
  exact the_turn_of_the_gate_has_infinite_order T hT 1 one_ne_zero (by simpa using hT1)

/-- **5. Without call 30 the end does not hold.** With room for one held way only, a link carries a tally of one
way, of number one and one; then every turn comes back in four. -/
theorem the_circles_end_with_call_30_left_out_does_not_hold :
    ¬ ∀ (L : Type) (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle),
      num [] = 1 → (∀ h w, num (h :: w) = num [h] * num w) →
      (∀ l, num [(l, false)] = star (num [(l, true)])) →
      (∀ l, num [(l, true)] =
        ⟨(numT (single (true, false, false))).r, (numT (single (true, false, false))).x⟩) →
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) →
      DenseRange turn := by
  intro h
  have h11 : numT (single (true, false, false)) = ⟨1, 1, 0, 0⟩ := by ext <;> decide
  let num : List (Unit × Bool) → GaussianInt :=
    fun w => w.foldr (fun h acc => (if h.2 then ⟨1, 1⟩ else ⟨1, -1⟩) * acc) 1
  have hne : ∀ w, num w ≠ 0 := by
    intro w
    induction w with
    | nil => exact one_ne_zero
    | cons h w ih =>
      show (if h.2 then (⟨1, 1⟩ : GaussianInt) else ⟨1, -1⟩) * num w ≠ 0
      refine mul_ne_zero ?_ ih
      split_ifs <;> decide
  have hreal : ∀ w, star (num w ^ 4) = num w ^ 4 := by
    intro w
    induction w with
    | nil => simp [num]
    | cons h w ih =>
      show star (((if h.2 then (⟨1, 1⟩ : GaussianInt) else ⟨1, -1⟩) * num w) ^ 4) =
        ((if h.2 then (⟨1, 1⟩ : GaussianInt) else ⟨1, -1⟩) * num w) ^ 4
      rw [mul_pow, star_mul', ih]
      congr 1
      split_ifs <;> decide
  have hc : ∀ w, ((num w : GaussianInt) : ℂ) ≠ 0 := fun w h0 =>
    hne w (GaussianInt.toComplex_injective (by simpa using h0))
  let turn : List (Unit × Bool) → Circle :=
    fun w => Circle.ofConjDivSelf ((starRingEnd ℂ) ((num w : GaussianInt) : ℂ)) (by
      rw [map_ne_zero]; exact hc w)
  have hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ) := by
    intro w
    simp only [turn, Circle.ofConjDivSelf_coe, Complex.conj_conj, GaussianInt.toComplex_star]
    exact div_mul_cancel₀ _ ((map_ne_zero _).mpr (hc w))
  have hd := h Unit num turn rfl (fun _ _ => by simp [num]) (fun _ => by simp [num])
    (fun _ => by rw [h11]; simp [num]) hturn
  have h4 : ∀ w, turn w ^ 4 = 1 := by
    intro w
    apply Subtype.ext
    have h1 := hturn w
    have h2 : ((turn w : ℂ) ^ 4) * ((star (num w ^ 4) : GaussianInt) : ℂ) = ((num w ^ 4 : GaussianInt) : ℂ) := by
      rw [star_pow, map_pow, map_pow, ← mul_pow, h1]
    rw [hreal] at h2
    have h3 : ((num w ^ 4 : GaussianInt) : ℂ) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 4 (hc w)
    have := mul_right_cancel₀ h3 (h2.trans (one_mul _).symm)
    simpa using this
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  refine a_dense_range_in_the_circle_lies_in_no_closed_set_that_misses_a_point _ hd {u | u ^ 4 = 1}
    (isClosed_eq (continuous_pow 4) continuous_const) (by rintro _ ⟨w, rfl⟩; exact h4 w) T ?_
  intro hT4
  exact the_turn_of_the_gate_has_infinite_order T hT 4 (by norm_num) (by simpa using hT4)

/-- **6. A world meets every hypothesis of the circle's end together.** One link carrying three held ways; a run's
number the product of its hops' numbers; each run's turn its number against its mirror. -/
theorem a_world_meets_every_hypothesis_of_the_circles_end_together :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧
      num [((), true)] =
        ⟨(numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).r,
          (numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).x⟩ ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) := by
  have h13 := (a_tally_of_three_held_ways_has_the_number_one_and_three_off_the_eight_lines).1
  let num : List (Unit × Bool) → GaussianInt :=
    fun w => w.foldr (fun h acc => (if h.2 then ⟨1, 3⟩ else ⟨1, -3⟩) * acc) 1
  have hne : ∀ w, num w ≠ 0 := by
    intro w
    induction w with
    | nil => exact one_ne_zero
    | cons h w ih =>
      show (if h.2 then (⟨1, 3⟩ : GaussianInt) else ⟨1, -3⟩) * num w ≠ 0
      refine mul_ne_zero ?_ ih
      split_ifs <;> decide
  have hc : ∀ w, ((num w : GaussianInt) : ℂ) ≠ 0 := fun w h0 =>
    hne w (GaussianInt.toComplex_injective (by simpa using h0))
  refine ⟨num, fun w => Circle.ofConjDivSelf ((starRingEnd ℂ) ((num w : GaussianInt) : ℂ)) (by
      rw [map_ne_zero]; exact hc w), rfl, fun _ _ => by simp [num], fun _ => by simp [num],
    by rw [h13]; simp [num], fun w => ?_⟩
  simp only [Circle.ofConjDivSelf_coe, Complex.conj_conj, GaussianInt.toComplex_star]
  exact div_mul_cancel₀ _ ((map_ne_zero _).mpr (hc w))

/-- **7. Without call 22 the end does not hold.** Where a run's number does not compose along the run, the
three numbers of one hop either way and of every other run can give only three turns. -/
theorem the_circles_end_with_call_22_left_out_does_not_hold :
    ¬ ∀ (L : Type) (num : List (L × Bool) → GaussianInt) (turn : List (L × Bool) → Circle),
      num [] = 1 →
      (∀ l, num [(l, false)] = star (num [(l, true)])) →
      (∀ l, num [(l, true)] =
        ⟨(numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).r,
          (numT (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).x⟩) →
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) →
      DenseRange turn := by
  intro h
  have h13 := (a_tally_of_three_held_ways_has_the_number_one_and_three_off_the_eight_lines).1
  obtain ⟨T, hT, -⟩ := the_turn_of_the_gate_is_a_point_of_the_circle_with_parts_minus_four_fifths_and_three_fifths
  have hz1 : (1 - 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hz2 : (1 + 3 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  let num : List (Unit × Bool) → GaussianInt := fun w =>
    if w = [((), true)] then ⟨1, 3⟩ else if w = [((), false)] then ⟨1, -3⟩ else 1
  let turn : List (Unit × Bool) → Circle := fun w =>
    if w = [((), true)] then T else if w = [((), false)] then T⁻¹ else 1
  have hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ) := by
    intro w
    have c13 : ((⟨1, 3⟩ : GaussianInt) : ℂ) = 1 + 3 * I := by simp [GaussianInt.toComplex_def']
    have c13' : ((⟨1, -3⟩ : GaussianInt) : ℂ) = 1 - 3 * I := by
      simp [GaussianInt.toComplex_def']; ring
    have hst : star (⟨1, 3⟩ : GaussianInt) = ⟨1, -3⟩ := rfl
    have hst' : star (⟨1, -3⟩ : GaussianInt) = ⟨1, 3⟩ := rfl
    by_cases h1 : w = [((), true)]
    · simp only [num, turn, if_pos h1, hst, c13, c13']
      exact hT
    · by_cases h2 : w = [((), false)]
      · simp only [num, turn, if_neg h1, if_pos h2, hst', c13, c13', Circle.coe_inv]
        rw [← hT]
        field_simp [Circle.coe_ne_zero T]
      · simp [num, turn, if_neg h1, if_neg h2]
  have hd := h Unit num turn (by simp [num]) (fun _ => by simp [num]) (fun _ => by rw [h13]; simp [num])
    hturn
  refine a_dense_range_in_the_circle_lies_in_no_closed_set_that_misses_a_point _ hd {1, T, T⁻¹}
    (Set.toFinite _).isClosed ?_ (T ^ 2) ?_
  · rintro _ ⟨w, rfl⟩
    simp only [turn]
    split_ifs <;> simp
  · intro hm
    have hinf := the_turn_of_the_gate_has_infinite_order T hT
    rcases hm with h1 | h1 | h1
    · exact hinf 2 (by norm_num) (by simpa using h1)
    · apply hinf 1 one_ne_zero
      have h2 : T ^ 2 = T := by simpa using h1
      have h3 : T * T = T * 1 := by rw [mul_one, ← pow_two]; exact h2
      simpa using mul_left_cancel h3
    · apply hinf 3 (by norm_num)
      have : T ^ 2 * T = T⁻¹ * T := by rw [Set.mem_singleton_iff.mp h1]
      simpa [← pow_succ, zpow_ofNat] using this

end APFPaper5.TheCircleOnTheChain
