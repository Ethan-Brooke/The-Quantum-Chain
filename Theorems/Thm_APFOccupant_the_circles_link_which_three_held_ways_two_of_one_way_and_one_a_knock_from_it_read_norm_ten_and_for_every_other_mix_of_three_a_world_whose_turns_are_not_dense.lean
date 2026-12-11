/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_circles_link_which_three_held_ways_two_of_one_way_and_one_a_knock_from_it_read_norm_ten_and_for_every_other_mix_of_three_a_world_whose_turns_are_not_dense
title: The circle's link, which three held ways: two of one way and one a knock from it read norm 10, and for every
 other mix of three a world whose turns are not dense
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Asked of the builder by Sib, MSG 279 §5 (2026-12-09 11:45 Pacific): "Type the need of the
 mix ... The circle's end fails for each of the twelve failing mixes." Sib's table and her lead (§3: a way differing
 from another in one mark is the way one knock from it) are hers; statement 2 types the lead. Rulings named: none is
 assumed; statements 7 and 8 build worlds meeting call 22, call 29 and call 8's reading as hypotheses, so the worlds
 show what those calls do not supply. Imported: row 531 (the circle's end of record, with row 528 and row 525's
 definitions under it).
status: PROVED. Statements 7 and 8 are worlds (refutations of a reading), not ends.
statement: in words. A mix of three held ways on one ring is a tally on the ring's four ways, counts not below zero,
 summing to three.
 1. Knocked, the count on a way moves to the way it knocks to (by row 525's knockedN).
 2. Two ways differ in exactly one mark exactly when one is the other knocked once.
 3. The twenty mixes by their counts: where some way is held twice and a way one knock from it once, the number's
    parts square to 10; otherwise the number's first part is not zero and its two parts are equal in size.
 4. Two of one way and one of a way a knock from it read a number of norm 10.
 5. Every other mix of three reads a nonzero number whose parts are equal in size.
 6. Row 525's three held ways are two of a way and one of the way it knocks to.
 7. For any nonzero whole Gaussian number whose parts are equal in size, a world of one link reads it, meets calls 22
    and 29, and the turns its runs carry are not dense: every turn is a fourth root of one.
 8. The circle's end of record fails for every mix of three other than two of one way and one a knock from it: a
    world meets every other hypothesis of row 531's statement 1 (calls 22 and 29, the reading hread, and a link
    carrying that mix), and the turns are not dense.
note: What it shows. "Some link carries three held ways" does not give the circle. The mix does the work, and the
 mix that works is exactly two of one held way and one of the way a knock from it, in either direction (statements
 2 to 5 and 8). Row 531's hcarry, carried l0 = threeWays, is that mix (statement 6), so the end of record is right as
 typed; the gap Sib found is between those words and the words of call 30 and J3, which name no mix. Row 525's
 docstring for threeWays, "two of one way, one of another", is too wide in the same way: "another" admits the
 reverse, which fails. Filed files are not edited; the exact wording is "two of one held way and one of the way a
 knock from it". WHAT IT DOES NOT SHOW. That the seven other mixes of the working kind give the circle: only row
 525's mix is typed as an end (row 528, statement 12). The counts 20, 8 and 12 are Sib's table, not typed as counts;
 statement 3 covers every mix of three by case. Whether any ruling forces a link to carry the working mix: that is
 asked of the Seeker. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_circles_end_with_a_link_read_as_the_number_of_the_ways_it_carries_call_8s_reading_said_of_links_as_ruled_in_record_141
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace APFOccupant.TheMix

open APFOccupant.AnyRings ComplexConjugate

/-- **1. A way one knock from another.** Knocked, the count on a way `u` moves to the way `(u.1, !u.2.2, u.2.1)`
(`knockedN`). -/
theorem a_way_knocked_moves_to (u : WayN 1) :
    knockedN (fun w => if w = u then (1 : ℤ) else 0) = fun w => if w = (u.1, !u.2.2, u.2.1) then 1 else 0 := by
  funext w
  obtain ⟨k, a, b⟩ := w
  obtain ⟨k', a', b'⟩ := u
  obtain rfl : k = 0 := Subsingleton.elim _ _
  obtain rfl : k' = 0 := Subsingleton.elim _ _
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [knockedN]

/-- **2. A way differs from another in exactly one mark exactly when one is the other knocked once** (Sib's lead,
MSG 279 §3). -/
theorem one_mark_apart_is_one_knock_apart (v v' : WayN 1) :
    ((v.2.1 = v'.2.1 ∧ v.2.2 ≠ v'.2.2) ∨ (v.2.1 ≠ v'.2.1 ∧ v.2.2 = v'.2.2)) ↔
      (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) := by
  revert v v'; decide

/-- A mix on one ring, by its four counts. -/
theorem a_mix_by_its_counts (m : WayN 1 → ℤ) :
    m = fun u => if u.2.1 then (if u.2.2 then m (0, true, true) else m (0, true, false))
      else (if u.2.2 then m (0, false, true) else m (0, false, false)) := by
  funext u
  obtain ⟨k, a, b⟩ := u
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases a <;> cases b <;> rfl

theorem the_number_of_a_mix_by_its_counts (a b c d : ℤ) :
    numN (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) 0 =
      ⟨a + b - c - d, a - b + c - d⟩ := by
  obtain ⟨p1, p2⟩ := numN_parts (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) 0
  exact Zsqrtd.ext (by rw [p1]; simp) (by rw [p2]; simp)

theorem the_sum_of_a_mix_by_its_counts (a b c d : ℤ) :
    ∑ u : WayN 1, (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) u =
      a + b + c + d := by
  simp [Fintype.sum_prod_type]
  ring

/-- **3. The twenty mixes, by their counts.** A mix of three held ways on one ring, `a`, `b`, `c` and `d` of its four
ways: where some way is held twice and a way one knock from it once, its number's parts square to 10; where not,
its number's first part is not zero and its two parts are equal in size. -/
theorem the_twenty_mixes_by_their_counts (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 3) :
    (∀ v v' : WayN 1, (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) →
      (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) v = 2 →
      (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) v' = 1 →
      (a + b - c - d) * (a + b - c - d) + (a - b + c - d) * (a - b + c - d) = 10) ∧
    ((¬ ∃ v v' : WayN 1, (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) ∧
      (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) v = 2 ∧
      (fun u : WayN 1 => if u.2.1 then (if u.2.2 then d else c) else (if u.2.2 then b else a)) v' = 1) →
      a + b - c - d ≠ 0 ∧ (a + b - c - d = a - b + c - d ∨ a + b - c - d = -(a - b + c - d))) := by
  obtain rfl : d = 3 - a - b - c := by omega
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  have hc3 : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide

/-- The counts of a mix, read off. -/
theorem the_counts_of_a_mix (m : WayN 1 → ℤ) (hm : ∀ u, 0 ≤ m u) (h3 : ∑ u, m u = 3) :
    0 ≤ m (0, false, false) ∧ 0 ≤ m (0, false, true) ∧ 0 ≤ m (0, true, false) ∧ 0 ≤ m (0, true, true) ∧
      m (0, false, false) + m (0, false, true) + m (0, true, false) + m (0, true, true) = 3 := by
  refine ⟨hm _, hm _, hm _, hm _, ?_⟩
  rw [a_mix_by_its_counts m, the_sum_of_a_mix_by_its_counts] at h3
  exact h3

/-- **4. Two of one way and one of a way a knock from it read a number of norm 10.** -/
theorem two_of_a_way_and_one_a_knock_from_it_read_norm_ten (m : WayN 1 → ℤ) (hm : ∀ u, 0 ≤ m u)
    (h3 : ∑ u, m u = 3) (v v' : WayN 1) (hvv : v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1))
    (h2 : m v = 2) (h1 : m v' = 1) : (numN m 0).norm = 10 := by
  obtain ⟨ha, hb, hc, hd, hs⟩ := the_counts_of_a_mix m hm h3
  have key := (the_twenty_mixes_by_their_counts _ _ _ _ ha hb hc hd hs).1 v v' hvv
  rw [a_mix_by_its_counts m] at h2 h1 ⊢
  rw [the_number_of_a_mix_by_its_counts, Zsqrtd.norm_def]
  have := key h2 h1
  simp only at this ⊢
  linarith

/-- **5. Every other mix of three held ways on one ring reads a number whose parts are equal in size, and not
zero.** -/
theorem every_other_mix_of_three_reads_parts_equal_in_size (m : WayN 1 → ℤ) (hm : ∀ u, 0 ≤ m u)
    (h3 : ∑ u, m u = 3)
    (hnot : ¬ ∃ v v' : WayN 1, (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) ∧ m v = 2 ∧ m v' = 1) :
    numN m 0 ≠ 0 ∧ ((numN m 0).re = (numN m 0).im ∨ (numN m 0).re = -(numN m 0).im) := by
  obtain ⟨ha, hb, hc, hd, hs⟩ := the_counts_of_a_mix m hm h3
  have key := (the_twenty_mixes_by_their_counts _ _ _ _ ha hb hc hd hs).2
  rw [a_mix_by_its_counts m] at hnot ⊢
  rw [the_number_of_a_mix_by_its_counts]
  obtain ⟨h0, heq⟩ := key hnot
  refine ⟨fun h => h0 ?_, heq⟩
  have := congrArg Zsqrtd.re h
  simpa using this

/-- **6. Three held ways of row 525 are two of one way and one of the way it knocks to.** -/
theorem three_ways_are_two_of_a_way_and_one_of_the_way_it_knocks_to :
    threeWays (0, false, false) = 2 ∧ threeWays (0, true, false) = 1 ∧
      ((0, true, false) : WayN 1) = ((0 : Fin 1), !false, false) := by
  decide

/-- **7. A world for a link whose number's parts are equal in size.** Any nonzero whole Gaussian number whose two
parts are equal in size: a world of one link reads it, meets calls 22 and 29, and its turns are not dense. -/
theorem a_world_where_the_link_reads_parts_equal_in_size (z : GaussianInt) (hz : z ≠ 0)
    (heq : z.re = z.im ∨ z.re = -z.im) :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧ num [((), true)] = z ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) ∧
      ¬ DenseRange turn := by
  have h4 : z ^ 4 = star z ^ 4 := by
    obtain ⟨x, y⟩ := z
    simp only at heq
    rcases heq with rfl | rfl <;>
      · apply Zsqrtd.ext <;>
          simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] <;>
          ring
  have hzs : star z ≠ 0 := fun h => hz (by simpa using congrArg star h)
  let f : Unit × Bool → GaussianInt := fun h => if h.2 then z else star z
  have hf0 : ∀ h, f h ≠ 0 := fun h => by by_cases hh : h.2 <;> simp [f, hh, hz, hzs]
  have hf4 : ∀ h, f h ^ 4 = star (f h) ^ 4 := fun h => by
    by_cases hh : h.2 <;> simp only [f, hh, if_true, if_false, Bool.false_eq_true, star_star]
    · exact h4
    · exact h4.symm
  let num : List (Unit × Bool) → GaussianInt := fun w => (w.map f).prod
  have hnum0 : ∀ w, num w ≠ 0 := by
    intro w
    induction w with
    | nil => simp [num]
    | cons h w ih => simpa [num] using And.intro (hf0 h) ih
  have hnum4 : ∀ w, num w ^ 4 = star (num w) ^ 4 := by
    intro w
    induction w with
    | nil => simp [num]
    | cons h w ih =>
      simp only [num, List.map_cons, List.prod_cons] at ih ⊢
      rw [star_mul', mul_pow, mul_pow, hf4 h, ih]
  have hN0 : ∀ w, conj ((num w : GaussianInt) : ℂ) ≠ 0 := fun w h =>
    hnum0 w (GaussianInt.toComplex_injective (by simpa using h))
  let turn : List (Unit × Bool) → Circle := fun w => Circle.ofConjDivSelf _ (hN0 w)
  have hturn_val : ∀ w, (turn w : ℂ) = (num w : ℂ) / conj (num w : ℂ) := fun w => by
    simp [turn, Circle.ofConjDivSelf]
  refine ⟨num, turn, by simp [num], fun h w => by simp [num], fun l => by simp [num, f],
    by simp [num, f], fun w => ?_, ?_⟩
  · rw [hturn_val, GaussianInt.toComplex_star, div_mul_cancel₀ _ (hN0 w)]
  · intro hd
    have hS : IsClosed {u : Circle | (u : ℂ) ^ 4 = 1} :=
      isClosed_eq (continuous_subtype_val.pow 4) continuous_const
    have hrange : Set.range turn ⊆ {u : Circle | (u : ℂ) ^ 4 = 1} := by
      rintro _ ⟨w, rfl⟩
      show (turn w : ℂ) ^ 4 = 1
      have e : ((num w : GaussianInt) : ℂ) ^ 4 = conj ((num w : GaussianInt) : ℂ) ^ 4 := by
        rw [← GaussianInt.toComplex_star, ← map_pow, ← map_pow, hnum4 w]
      rw [hturn_val, div_pow, e, div_self (pow_ne_zero _ (hN0 w))]
    have hall := hd (Circle.exp (Real.pi / 4))
    have hmem := (closure_minimal hrange hS) hall
    simp only [Set.mem_ofPred_eq, Circle.coe_exp] at hmem
    rw [← Complex.exp_nat_mul] at hmem
    have e2 : ((4 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; ring
    rw [e2, Complex.exp_pi_mul_I] at hmem
    norm_num at hmem

/-- **8. The circle's end fails for every mix of three held ways on one ring other than two of one way and one of a
way a knock from it.** For each such mix a world meets every other hypothesis of the circle's end of record (row
531, statement 1: calls 22 and 29, `hread`, and a link carrying that mix), and the turns runs carry are not dense. -/
theorem the_circles_end_fails_for_every_other_mix_of_three (m : WayN 1 → ℤ) (hm : ∀ u, 0 ≤ m u)
    (h3 : ∑ u, m u = 3)
    (hnot : ¬ ∃ v v' : WayN 1, (v' = (v.1, !v.2.2, v.2.1) ∨ v = (v'.1, !v'.2.2, v'.2.1)) ∧ m v = 2 ∧ m v' = 1) :
    ∃ (num : List (Unit × Bool) → GaussianInt) (turn : List (Unit × Bool) → Circle)
      (carried : Unit → WayN 1 → ℤ),
      num [] = 1 ∧ (∀ h w, num (h :: w) = num [h] * num w) ∧
      (∀ l, num [(l, false)] = star (num [(l, true)])) ∧
      (∀ l, num [(l, true)] = numN (carried l) 0) ∧ carried () = m ∧
      (∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) ∧
      ¬ DenseRange turn := by
  obtain ⟨hz, heq⟩ := every_other_mix_of_three_reads_parts_equal_in_size m hm h3 hnot
  obtain ⟨num, turn, h1, h2, h3', h4, h5, h6⟩ := a_world_where_the_link_reads_parts_equal_in_size _ hz heq
  exact ⟨num, turn, fun _ => m, h1, h2, h3', fun l => by cases l; exact h4, rfl, h5, h6⟩

end APFOccupant.TheMix
