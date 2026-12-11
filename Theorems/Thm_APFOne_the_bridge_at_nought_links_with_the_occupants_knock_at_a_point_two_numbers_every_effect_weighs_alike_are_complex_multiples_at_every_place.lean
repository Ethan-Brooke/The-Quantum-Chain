/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_bridge_at_nought_links_with_the_occupants_knock_at_a_point_two_numbers_every_effect_weighs_alike_are_complex_multiples_at_every_place
title: The bridge at nought links, with the occupant's knock at a point among its steps: at every place, two numbers
 not nought that every effect weighs alike are complex multiples. Four outcomes do it: the empty word on each side,
 one tick, and a word of three ticks with the occupant's knock after the first
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 08:22 Pacific: "Yes, proceed", to the question that ended
 this seat's reply before it: try item 3 on row 486, so that it rests on the 39 rather than on W-04. A direction; not a ruling. Item 3 is
 "the same differ by a complex multiple" (Sib's MSG 233, its third hypothesis; MSG 235, which proves it under the tube
 form, W-04). Row 486 (the bridge at nought links on the one world), row 487 (its scaling; statement 3 used here).
 The word with the knock was found by a search, by script, of every list of up to four steps from the origin (ticks
 along any axis, the common knock, and the occupant's knock at the origin or at a place one step from it): no list
 without the knock at a point gives an outcome whose row has a real cross term, and 36 lists of four steps with it do.
status: PROVED, of the definitions on file. SUPPLIED: nothing beyond row 486's definitions. Statement 8 takes "every
 effect weighs alike" of the two numbers each held alone as a mixture of one, at the place p.
statement: in words. A way's number v = (r, x, y, z) is read as two complex numbers u0 = r + i x and u1 = y + i z.
 1. The empty word, read at p on the side with the axis, reads r² + x².
 2. Read on the side against the axis, it reads y² + z².
 3. One tick along the first axis, read one step ahead on the side with the axis, reads (r − z)² + (x + y)².
 4. Three ticks along the first axis with the occupant's knock one step ahead after the first, read one step ahead on
    the side with the axis, reads 2((r − y)² + (x − z)²).
 5. If two numbers, w of weight not nought, are read alike by these four outcomes once each is scaled by its own
    weight, the two parts of u0 u1' − u1 u0' are nought.
 6. If those two parts are nought and w is not nought, then u = c u' for one complex number c.
 7. If every effect weighs the two numbers alike, held alone at p, every outcome reads them alike once scaled.
 8. **At every place, two numbers not nought that every effect of the bridge weighs alike are complex multiples.**
 9. The knock is what does it: (1, 0, 1, 0) and (1, 0, −1, 0) are not complex multiples, and statements 1 to 3 read
    them alike, while statement 4's word reads them 0 and 8.
note: Beside the chain. It gives MSG 233's third hypothesis at nought links, on the occupant's knock (record 122,
 under the 39) in place of the tube form's links (W-04). What it reads as "every effect" is row 486's effects; that
 these are among what continuations read is the reading Sib names in MSG 235. No lane. Nothing here says a weight is a
 probability. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_bridge_at_nought_links_a_numbers_record_weights_over_every_outcome_add_to_two_to_the_ticks_times_its_weight_so_the_bridges_scaling_is_forced_and_the_whole_effect_reads_one

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFPaper6.MarkWorld (relay partOn)

namespace APFOne.BridgeAtNought

theorem tickField_at (k : Fin 3) (ψ : V3 → Num4) (q : V3) :
    tickField k ψ q = ⟨(relay (ψ (behind k q))).r, (relay (ψ (behind k q))).x,
      (relay (ψ (ahead k q))).y, (relay (ψ (ahead k q))).z⟩ := rfl

theorem ahead_first (a b c : ℤ) : ahead 0 (⟨a, b, c⟩ : V3) = ⟨a + 1, b, c⟩ := rfl

theorem behind_first (a b c : ℤ) : behind 0 (⟨a, b, c⟩ : V3) = ⟨a - 1, b, c⟩ := rfl

/-- 1. The empty word reads the part with the axis. -/
theorem the_empty_word_reads_the_weight_of_the_part_with_the_axis (p : V3) (v : Num4) :
    reading [] p p true v = v.r ^ 2 + v.x ^ 2 := by
  simp [reading, run, onlyAt, partOn, weight]

/-- 2. The empty word reads the part against the axis. -/
theorem the_empty_word_reads_the_weight_of_the_part_against_the_axis (p : V3) (v : Num4) :
    reading [] p p false v = v.y ^ 2 + v.z ^ 2 := by
  simp [reading, run, onlyAt, partOn, weight]

/-- 3. One tick along the first axis, read one step ahead on the side with the axis. -/
theorem one_tick_read_one_step_ahead (p : V3) (v : Num4) :
    reading [.tick 0] p (ahead 0 p) true v = (v.r - v.z) ^ 2 + (v.x + v.y) ^ 2 := by
  obtain ⟨a, b, c⟩ := p
  have e1 : behind 0 (ahead 0 (⟨a, b, c⟩ : V3)) = ⟨a, b, c⟩ := by rw [ahead_first, behind_first]; simp
  show weight (partOn true (tickField 0 (onlyAt ⟨a, b, c⟩ v) (ahead 0 ⟨a, b, c⟩))) = _
  rw [tickField_at, e1]
  simp only [onlyAt, if_true, partOn, weight, relay]
  ring

/-- 4. Three ticks along the first axis with the occupant's knock one step ahead after the first. -/
theorem three_ticks_with_the_occupants_knock_read_one_step_ahead (p : V3) (v : Num4) :
    reading [.tick 0, .knockAt (ahead 0 p), .tick 0, .tick 0] p (ahead 0 p) true v =
      2 * ((v.r - v.y) ^ 2 + (v.x - v.z) ^ 2) := by
  obtain ⟨a, b, c⟩ := p
  have e1 : behind 0 (ahead 0 (⟨a, b, c⟩ : V3)) = ⟨a, b, c⟩ := by rw [ahead_first, behind_first]; simp
  have e2 : ahead 0 (behind 0 (⟨a, b, c⟩ : V3)) = ⟨a, b, c⟩ := by rw [behind_first, ahead_first]; simp
  have n1 : behind 0 (behind 0 (⟨a, b, c⟩ : V3)) ≠ ⟨a, b, c⟩ := by
    rw [behind_first, behind_first]; intro h; have := congrArg V3.x h; simp at this; omega
  have n2 : ahead 0 (ahead 0 (⟨a, b, c⟩ : V3)) ≠ ⟨a, b, c⟩ := by
    rw [ahead_first, ahead_first]; intro h; have := congrArg V3.x h; simp at this; omega
  have n3 : ¬ ((behind 0 (⟨a, b, c⟩ : V3)).x = (ahead 0 (⟨a, b, c⟩ : V3)).x ∧
      (behind 0 (⟨a, b, c⟩ : V3)).y = (ahead 0 (⟨a, b, c⟩ : V3)).y ∧
      (behind 0 (⟨a, b, c⟩ : V3)).z = (ahead 0 (⟨a, b, c⟩ : V3)).z) := by
    rw [behind_first, ahead_first]; rintro ⟨h, -, -⟩; simp at h; omega
  have hZA : tickField 0 (onlyAt ⟨a, b, c⟩ v) (ahead 0 ⟨a, b, c⟩) = ⟨(relay v).r, (relay v).x, 0, 0⟩ := by
    rw [tickField_at, e1]; simp only [onlyAt, if_neg n2]; simp [relay]
  have hZB : tickField 0 (onlyAt ⟨a, b, c⟩ v) (behind 0 ⟨a, b, c⟩) = ⟨0, 0, (relay v).y, (relay v).z⟩ := by
    rw [tickField_at, e2]; simp only [onlyAt, if_neg n1]; simp [relay]
  have hYA : knockAt (ahead 0 ⟨a, b, c⟩) (tickField 0 (onlyAt ⟨a, b, c⟩ v)) (ahead 0 ⟨a, b, c⟩) =
      iTurn ⟨(relay v).r, (relay v).x, 0, 0⟩ := by
    unfold knockAt; rw [if_pos ⟨rfl, rfl, rfl⟩, hZA]
  have hYB : knockAt (ahead 0 ⟨a, b, c⟩) (tickField 0 (onlyAt ⟨a, b, c⟩ v)) (behind 0 ⟨a, b, c⟩) =
      ⟨0, 0, (relay v).y, (relay v).z⟩ := by
    unfold knockAt; rw [if_neg n3, hZB]
  show weight (partOn true (tickField 0 (tickField 0 (knockAt (ahead 0 ⟨a, b, c⟩)
    (tickField 0 (onlyAt ⟨a, b, c⟩ v)))) (ahead 0 ⟨a, b, c⟩))) = _
  rw [tickField_at 0 _ (ahead 0 ⟨a, b, c⟩), e1, tickField_at 0 _ ⟨a, b, c⟩, hYA, hYB]
  simp only [partOn, weight, relay, iTurn, turnInPlace, qmul]
  ring

/-- 5, the algebra. With `W = A + B` and `W' = A' + B'`: if `A W' = A' W`, `Q W' = Q' W`, `P W' = P' W` and
`P'² + Q'² = A' B'`, then `W' (A B' + B A' - 2 P P' - 2 Q Q') = 0`. -/
theorem the_algebra_of_the_four_outcomes (A B P Q A' B' P' Q' : ℤ)
    (h1 : A * (A' + B') = A' * (A + B)) (h3 : Q * (A' + B') = Q' * (A + B))
    (h4 : P * (A' + B') = P' * (A + B)) (hid : P' ^ 2 + Q' ^ 2 = A' * B') :
    (A' + B') * (A * B' + B * A' - 2 * P * P' - 2 * Q * Q') = 0 := by
  linear_combination (B' - A') * h1 - 2 * P' * h4 - 2 * Q' * h3 - 2 * (A + B) * hid

/-- 5. Read alike by the four outcomes, once each is scaled by its own weight, the two parts of `u0 u1' - u1 u0'`
are nought. -/
theorem read_alike_by_the_four_outcomes_the_cross_determinant_is_nought (v w : Num4) (hw : weight w ≠ 0)
    (h1 : (v.r ^ 2 + v.x ^ 2) * weight w = (w.r ^ 2 + w.x ^ 2) * weight v)
    (h2 : (v.y ^ 2 + v.z ^ 2) * weight w = (w.y ^ 2 + w.z ^ 2) * weight v)
    (h3 : ((v.r - v.z) ^ 2 + (v.x + v.y) ^ 2) * weight w = ((w.r - w.z) ^ 2 + (w.x + w.y) ^ 2) * weight v)
    (h4 : (2 * ((v.r - v.y) ^ 2 + (v.x - v.z) ^ 2)) * weight w =
      (2 * ((w.r - w.y) ^ 2 + (w.x - w.z) ^ 2)) * weight v) :
    v.r * w.y - v.x * w.z - v.y * w.r + v.z * w.x = 0 ∧
      v.r * w.z + v.x * w.y - v.y * w.x - v.z * w.r = 0 := by
  obtain ⟨r, x, y, z⟩ := v
  obtain ⟨R, X, Y, Z⟩ := w
  simp only [weight] at hw h1 h2 h3 h4 ⊢
  have eW : r ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (r ^ 2 + x ^ 2) + (y ^ 2 + z ^ 2) := by ring
  have eW' : R ^ 2 + X ^ 2 + Y ^ 2 + Z ^ 2 = (R ^ 2 + X ^ 2) + (Y ^ 2 + Z ^ 2) := by ring
  have e3 : (r - z) ^ 2 + (x + y) ^ 2 = (r ^ 2 + x ^ 2) + (y ^ 2 + z ^ 2) + 2 * (x * y - r * z) := by ring
  have e3' : (R - Z) ^ 2 + (X + Y) ^ 2 = (R ^ 2 + X ^ 2) + (Y ^ 2 + Z ^ 2) + 2 * (X * Y - R * Z) := by ring
  have e4 : 2 * ((r - y) ^ 2 + (x - z) ^ 2) = 2 * ((r ^ 2 + x ^ 2) + (y ^ 2 + z ^ 2) - 2 * (r * y + x * z)) := by
    ring
  have e4' : 2 * ((R - Y) ^ 2 + (X - Z) ^ 2) = 2 * ((R ^ 2 + X ^ 2) + (Y ^ 2 + Z ^ 2) - 2 * (R * Y + X * Z)) := by
    ring
  have eD : (r * Y - x * Z - y * R + z * X) ^ 2 + (r * Z + x * Y - y * X - z * R) ^ 2 =
      (r ^ 2 + x ^ 2) * (Y ^ 2 + Z ^ 2) + (y ^ 2 + z ^ 2) * (R ^ 2 + X ^ 2) -
        2 * (r * y + x * z) * (R * Y + X * Z) - 2 * (x * y - r * z) * (X * Y - R * Z) := by ring
  have eid : (R * Y + X * Z) ^ 2 + (X * Y - R * Z) ^ 2 = (R ^ 2 + X ^ 2) * (Y ^ 2 + Z ^ 2) := by ring
  rw [eW, eW'] at h1 h2 h3 h4
  rw [eW'] at hw
  rw [e3, e3'] at h3
  rw [e4, e4'] at h4
  generalize r * Y - x * Z - y * R + z * X = d1 at eD ⊢
  generalize r * Z + x * Y - y * X - z * R = d2 at eD ⊢
  generalize r ^ 2 + x ^ 2 = A at h1 h2 h3 h4 eD
  generalize y ^ 2 + z ^ 2 = B at h1 h2 h3 h4 eD
  generalize r * y + x * z = P at h4 eD
  generalize x * y - r * z = Q at h3 eD
  generalize R ^ 2 + X ^ 2 = A' at h1 h2 h3 h4 eD eid hw
  generalize Y ^ 2 + Z ^ 2 = B' at h1 h2 h3 h4 eD eid hw
  generalize R * Y + X * Z = P' at h4 eD eid
  generalize X * Y - R * Z = Q' at h3 eD eid
  have hQ2 : 2 * (Q * (A' + B') - Q' * (A + B)) = 0 := by linear_combination h3 - h1 - h2
  have hQ : Q * (A' + B') = Q' * (A + B) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hQ2).resolve_left (by norm_num))
  have hP4 : -4 * (P * (A' + B') - P' * (A + B)) = 0 := by linear_combination h4 - 2 * h1 - 2 * h2
  have hP : P * (A' + B') = P' * (A + B) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hP4).resolve_left (by norm_num))
  have key := the_algebra_of_the_four_outcomes A B P Q A' B' P' Q' h1 hQ hP eid
  rw [← eD] at key
  have hd := (mul_eq_zero.1 key).resolve_left hw
  constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2]

/-- 6. With the two parts of the cross determinant nought and `w` not nought, `u = c u'`. -/
theorem with_the_cross_determinant_nought_the_numbers_are_complex_multiples (v w : Num4) (hw : weight w ≠ 0)
    (hr : v.r * w.y - v.x * w.z - v.y * w.r + v.z * w.x = 0)
    (hi : v.r * w.z + v.x * w.y - v.y * w.x - v.z * w.r = 0) :
    ∃ c : ℂ, cpart true v = c * cpart true w ∧ cpart false v = c * cpart false w := by
  have hr' : (v.r : ℝ) * w.y - v.x * w.z - v.y * w.r + v.z * w.x = 0 := by exact_mod_cast hr
  have hi' : (v.r : ℝ) * w.z + v.x * w.y - v.y * w.x - v.z * w.r = 0 := by exact_mod_cast hi
  have key : cpart true v * cpart false w = cpart false v * cpart true w := by
    apply Complex.ext
    · simp only [cpart, Complex.mul_re]; linear_combination hr'
    · simp only [cpart, Complex.mul_im]; linear_combination hi'
  by_cases h0 : cpart true w = 0
  · have h1 : cpart false w ≠ 0 := by
      intro h1
      apply hw
      have a := congrArg Complex.re h0; have b := congrArg Complex.im h0
      have c := congrArg Complex.re h1; have d := congrArg Complex.im h1
      simp only [cpart, Complex.zero_re, Complex.zero_im] at a b c d
      have a' : w.r = 0 := by exact_mod_cast a
      have b' : w.x = 0 := by exact_mod_cast b
      have c' : w.y = 0 := by exact_mod_cast c
      have d' : w.z = 0 := by exact_mod_cast d
      simp [weight, a', b', c', d']
    refine ⟨cpart false v / cpart false w, ?_, (div_mul_cancel₀ _ h1).symm⟩
    rw [h0, mul_zero]
    rw [h0, mul_zero] at key
    exact (mul_eq_zero.1 key).resolve_right h1
  · refine ⟨cpart true v / cpart true w, (div_mul_cancel₀ _ h0).symm, ?_⟩
    field_simp
    linear_combination -key

/-- 7. If every effect weighs two numbers alike, each held alone at `p`, every outcome reads them alike once each is
scaled by its own weight. -/
theorem every_effect_alike_gives_every_outcome_alike (p : V3) (v w : Num4) (hv : weight v ≠ 0)
    (hw : weight w ≠ 0)
    (h : ∀ x : Eff p,
      worldWeight p ⟨1, ⟨fun _ => (1, v), fun _ => ⟨zero_le_one, hv⟩, by simp⟩⟩ x =
        worldWeight p ⟨1, ⟨fun _ => (1, w), fun _ => ⟨zero_le_one, hw⟩, by simp⟩⟩ x)
    (m : Meas) (q : V3) (s : Bool) :
    reading m p q s v * weight w = reading m p q s w * weight v := by
  by_cases hq : q ∈ reach {p} m
  · have e := h ⟨m, {(⟨q, hq⟩, s)}⟩
    simp only [worldWeight, Finset.sum_singleton, Rat.cast_one, one_mul] at e
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at e
    have h2 : (2 : ℝ) ^ ticks m ≠ 0 := pow_ne_zero _ two_ne_zero
    have hv' : (weight v : ℝ) ≠ 0 := by exact_mod_cast hv
    have hw' : (weight w : ℝ) ≠ 0 := by exact_mod_cast hw
    rw [div_eq_div_iff (mul_ne_zero h2 hv') (mul_ne_zero h2 hw')] at e
    have e' : ((reading m p q s v * weight w : ℤ) : ℝ) = ((reading m p q s w * weight v : ℤ) : ℝ) := by
      push_cast
      have e2 : ((reading m p q s v : ℝ) * (weight w : ℝ)) * (2 : ℝ) ^ ticks m =
          ((reading m p q s w : ℝ) * (weight v : ℝ)) * (2 : ℝ) ^ ticks m := by linear_combination e
      exact mul_right_cancel₀ h2 e2
    exact_mod_cast e'
  · have zv := after_a_list_a_field_is_nought_off_the_places_it_can_reach m {p} (onlyAt p v)
      (onlyAt_nought_off p v) q hq
    have zw := after_a_list_a_field_is_nought_off_the_places_it_can_reach m {p} (onlyAt p w)
      (onlyAt_nought_off p w) q hq
    simp only [reading, zv, zw]
    cases s <;> simp [partOn, weight]

/-- 8. **At every place, two numbers not nought that every effect of the bridge at nought links weighs alike, each held
alone there, are complex multiples.** -/
theorem at_every_place_two_numbers_every_effect_weighs_alike_are_complex_multiples (p : V3) (v w : Num4)
    (hv : weight v ≠ 0) (hw : weight w ≠ 0)
    (h : ∀ x : Eff p,
      worldWeight p ⟨1, ⟨fun _ => (1, v), fun _ => ⟨zero_le_one, hv⟩, by simp⟩⟩ x =
        worldWeight p ⟨1, ⟨fun _ => (1, w), fun _ => ⟨zero_le_one, hw⟩, by simp⟩⟩ x) :
    ∃ c : ℂ, cpart true v = c * cpart true w ∧ cpart false v = c * cpart false w := by
  have o := every_effect_alike_gives_every_outcome_alike p v w hv hw h
  have h1 := o [] p true
  have h2 := o [] p false
  have h3 := o [.tick 0] (ahead 0 p) true
  have h4 := o [.tick 0, .knockAt (ahead 0 p), .tick 0, .tick 0] (ahead 0 p) true
  rw [the_empty_word_reads_the_weight_of_the_part_with_the_axis,
    the_empty_word_reads_the_weight_of_the_part_with_the_axis] at h1
  rw [the_empty_word_reads_the_weight_of_the_part_against_the_axis,
    the_empty_word_reads_the_weight_of_the_part_against_the_axis] at h2
  rw [one_tick_read_one_step_ahead, one_tick_read_one_step_ahead] at h3
  rw [three_ticks_with_the_occupants_knock_read_one_step_ahead,
    three_ticks_with_the_occupants_knock_read_one_step_ahead] at h4
  obtain ⟨hr, hi⟩ := read_alike_by_the_four_outcomes_the_cross_determinant_is_nought v w hw h1 h2 h3 h4
  exact with_the_cross_determinant_nought_the_numbers_are_complex_multiples v w hw hr hi

/-- 9. The knock is what does it. `(1, 0, 1, 0)` and `(1, 0, -1, 0)` are not complex multiples; the empty word on each
side and the one tick read them alike; the word with the occupant's knock reads them 0 and 8. -/
theorem the_knock_tells_apart_two_numbers_that_are_not_complex_multiples (p : V3) :
    (¬ ∃ c : ℂ, cpart true ⟨1, 0, 1, 0⟩ = c * cpart true ⟨1, 0, -1, 0⟩ ∧
        cpart false ⟨1, 0, 1, 0⟩ = c * cpart false ⟨1, 0, -1, 0⟩) ∧
      reading [] p p true ⟨1, 0, 1, 0⟩ = reading [] p p true ⟨1, 0, -1, 0⟩ ∧
      reading [] p p false ⟨1, 0, 1, 0⟩ = reading [] p p false ⟨1, 0, -1, 0⟩ ∧
      reading [.tick 0] p (ahead 0 p) true ⟨1, 0, 1, 0⟩ = reading [.tick 0] p (ahead 0 p) true ⟨1, 0, -1, 0⟩ ∧
      reading [.tick 0, .knockAt (ahead 0 p), .tick 0, .tick 0] p (ahead 0 p) true ⟨1, 0, 1, 0⟩ = 0 ∧
      reading [.tick 0, .knockAt (ahead 0 p), .tick 0, .tick 0] p (ahead 0 p) true ⟨1, 0, -1, 0⟩ = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, h1, h2⟩
    have a := congrArg Complex.re h1
    have b := congrArg Complex.re h2
    have d := congrArg Complex.im h1
    simp [cpart, Complex.mul_re, Complex.mul_im] at a b d
    linarith
  · rw [the_empty_word_reads_the_weight_of_the_part_with_the_axis,
      the_empty_word_reads_the_weight_of_the_part_with_the_axis]
  · rw [the_empty_word_reads_the_weight_of_the_part_against_the_axis,
      the_empty_word_reads_the_weight_of_the_part_against_the_axis]; norm_num
  · rw [one_tick_read_one_step_ahead, one_tick_read_one_step_ahead]; norm_num
  · rw [three_ticks_with_the_occupants_knock_read_one_step_ahead]; norm_num
  · rw [three_ticks_with_the_occupants_knock_read_one_step_ahead]; norm_num

end APFOne.BridgeAtNought
