/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 724; research, record 196)
name: APFOne_the_tick_rules_three_readings_derived_a_turn_of_one_way_goes_with_the_knock_sums_add_by_the_ruling_and_a_tick_that_makes_the_next_axis_present_carries_the_turns_along
title: The tick rule's three readings derived: a turn of one way goes with the knock; sums add by the ruling; a tick
 that makes the next axis present carries the turns along
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:54 Pacific: "derive all three" (the readings T0, T1 and T2 of row
 1580). Built on row 1580 (the tick rule up to a Gaussian number), the joint of two ways and the K layer's
 operations on one way (Def_APFPaper6_TwoWaysAtAPlace), Sib's rows 1546 and 1547 (a hop of either way on the joint
 field), the grid world (Def_APFPaper6_MarksOnTheGrid) and the author's line of 20 November 13:10 HST (numbers
 multiply along a way and add where ways meet).
status: PROVED (standard axioms). What statements 6 to 8 are said of rests on premise P, named in the note.
statement: in words.
 T0.
 1. A turn of the first way of a joint that leaves the second as it was goes with the knock; so does a turn of the
    second that leaves the first. The knock of the first way of a pair is the knock of the second.
 2. Every turn from the far side is such a turn.
 3. The second and third units from the near side are not. So turns of the axes that are turns of one way are from
    the far side.
 T1.
 4. In the grid world a tick from an axis to the next always runs, keeps no record, leaves every mark as it was,
    and moves what is held along the next axis, with the relay for its coin.
 5. Of the axes' turns from the far side, the first alone keeps each heading's part on its heading: it is the turn
    of the axis whose headings the parts are, the present axis.
 6. A coin that carries the next axis's turn to the present axis's at one tick, and the turn of the axis after next
    to the present axis's at two, carries the turn of the axis after next to the next axis's at one tick. Row
    1580's second condition follows from its first, said at two ticks.
 T2 and the rule.
 7. A coin that adds as numbers add where ways meet, that moves one way of a joint and leaves the other as it was,
    and that makes the next axis present at one tick and at two, gives the grid's tick times a Gaussian number c.
 8. The least nonzero such coin has c = 1, i, minus 1 or minus i: the relay up to a power of the knock.
note: What is derived, and what is left. T0 is a theorem once the axes' turns are turns of one way: a turn done to
 one way of a joint, the other left as it was, goes with the knock, because the knock of either way of a pair is
 the other's (1); the near-side second and third units fail this, every far-side turn meets it (2, 3). T2: the knock
 half is the same theorem, the coin moving one way as a hop of either way moves one way on the joint field (Sib's
 rows 1546 and 1547); the sums half is the author's line of 20 November, a ruling. T1 is reduced to what "the tick
 makes the next axis present" says: carried through one tick, the next axis's turn is the present axis's; through
 two, the axis after next's is. The present axis's turn is the far-side first unit, the only axis turn that keeps
 the parts on their headings (5), and row 1580's second condition is then a theorem (6). Not a theorem: premise P,
 that a turn of the world done before a tick is the same turn after it, the tick turning nothing. This seat reads P
 from 4: a tick keeps no record and leaves every mark as it was. The hand (which axis is named next) stays a
 convention, and least weight a choice. Not shown: why whole numbers carry the number, or why the tick changes the
 axis at all. Research row: not an installed count change (record 196). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_tick_rule_derived_a_coin_that_goes_with_sums_and_the_knock_and_lays_a_ways_number_along_the_next_axis_is_the_relay_times_a_gaussian_number_least_the_relay_up_to_the_knock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays

namespace APFOne.TickRuleDerived

open APFOne.TickRule

/-- 1. The knock of the first way of a pair is the knock of the second. -/
theorem the_knock_of_either_way_of_a_pair_is_one (a b : Num4) : pairOf (quarter a) b = pairOf a (quarter b) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, quarter, cmul] <;> ring

/-- 1. A turn of the first way of a joint that leaves the second as it was goes with the knock. -/
theorem a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock (f : Num4 → Num4)
    (J : Joint2 → Joint2) (hJ : ∀ a b, J (pairOf a b) = pairOf (f a) b) (q : Num4) :
    f (quarter q) = quarter (f q) := by
  have h : pairOf (f (quarter q)) ⟨1, 0, 0, 0⟩ = pairOf (quarter (f q)) ⟨1, 0, 0, 0⟩ := by
    rw [← hJ, the_knock_of_either_way_of_a_pair_is_one, hJ, the_knock_of_either_way_of_a_pair_is_one]
  have h1 := congrArg (fun J : Joint2 => J.1) h
  have h2 := congrArg (fun J : Joint2 => J.2) h
  have a1 := congrArg Num4.r h1
  have a2 := congrArg Num4.x h1
  have a3 := congrArg Num4.r h2
  have a4 := congrArg Num4.x h2
  simp only [pairOf, cmul, mul_one, mul_zero, sub_zero, add_zero, zero_add] at a1 a2 a3 a4
  ext <;> assumption

/-- 1. A turn of the second way of a joint that leaves the first as it was goes with the knock. -/
theorem a_turn_of_the_second_way_that_leaves_the_first_as_it_was_goes_with_the_knock (f : Num4 → Num4)
    (J : Joint2 → Joint2) (hJ : ∀ a b, J (pairOf a b) = pairOf a (f b)) (q : Num4) :
    f (quarter q) = quarter (f q) := by
  have h : pairOf ⟨1, 0, 0, 0⟩ (f (quarter q)) = pairOf ⟨1, 0, 0, 0⟩ (quarter (f q)) := by
    rw [← hJ, ← the_knock_of_either_way_of_a_pair_is_one, hJ, ← the_knock_of_either_way_of_a_pair_is_one]
  have h1 := congrArg (fun J : Joint2 => J.1) h
  simp only [pairOf, cmul, one_mul, zero_mul, sub_zero, add_zero] at h1
  ext
  · have := congrArg Num4.r h1; simpa using this
  · have := congrArg Num4.x h1; simpa using this
  · have := congrArg Num4.y h1; simpa using this
  · have := congrArg Num4.z h1; simpa using this

/-- 2. A turn from the far side is a turn of one way that leaves the other as it was. -/
theorem a_turn_from_the_far_side_is_a_turn_of_the_first_way_that_leaves_the_second (u : Num4) :
    ∃ J : Joint2 → Joint2, ∀ a b, J (pairOf a b) = pairOf (farTurn u a) b := by
  refine ⟨actFirst (farTurn u ⟨1, 0, 0, 0⟩) (farTurn u ⟨0, 0, 1, 0⟩), fun a b => ?_⟩
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, pairOf, farTurn, qmul, cmul, nadd] <;> ring

/-- 3. The second and third units from the near side are no turn of one way that leaves the other. -/
theorem the_second_and_third_units_from_the_near_side_are_no_turn_of_one_way (J : Joint2 → Joint2) :
    ¬ (∀ a b, J (pairOf a b) = pairOf (nearTurn unitJ a) b) ∧
      ¬ (∀ a b, J (pairOf a b) = pairOf (nearTurn unitK a) b) := by
  constructor
  · intro hJ
    have := a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock _ J hJ ⟨1, 0, 0, 0⟩
    have := congrArg Num4.z this
    simp [nearTurn, unitJ, qmul, quarter] at this
  · intro hJ
    have := a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock _ J hJ ⟨1, 0, 0, 0⟩
    have h2 := congrArg Num4.y this
    simp [nearTurn, unitK, qmul, quarter] at h2

/-- 4. In the grid world a tick from an axis to the next always runs, keeps no record, leaves every mark as it
was, and moves what is held along the next axis with the relay for its coin. -/
theorem in_the_grid_world_a_tick_keeps_no_record_leaves_every_mark_and_moves_along_the_next_axis (k : Fin 3)
    (x : St) :
    runs (Fr.tick k) x ∧ kf (Fr.tick k) = ∅ ∧ (act (Fr.tick k) x).1 = x.1 ∧
      (act (Fr.tick k) x).2 = tickWith APFPaper6.MarkWorld.relay (k + 1) x.2 :=
  ⟨trivial, rfl, rfl, rfl⟩

/-- 5. Of the three axes' turns from the far side, the first alone keeps each heading's part on its heading;
the second and third move the part on the heading with the axis onto the heading against it. -/
theorem of_the_axes_turns_from_the_far_side_the_first_alone_keeps_each_headings_part_on_its_heading (r x y z : ℤ) :
    (farTurn unitI ⟨r, x, 0, 0⟩).y = 0 ∧ (farTurn unitI ⟨r, x, 0, 0⟩).z = 0 ∧
      (farTurn unitI ⟨0, 0, y, z⟩).r = 0 ∧ (farTurn unitI ⟨0, 0, y, z⟩).x = 0 ∧
      farTurn unitJ ⟨1, 0, 0, 0⟩ = ⟨0, 0, 1, 0⟩ ∧ farTurn unitK ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [farTurn, unitI, unitJ, unitK, qmul]

/-- 6. An operation on a way that carries the next axis's turn to the present axis's at one tick, and the turn
of the axis after next to the present axis's at two, carries the turn of the axis after next to the next axis's at
one tick. -/
theorem two_ticks_that_make_the_axis_after_next_present_carry_its_turn_to_the_next_axiss_at_one (A B : Num4)
    (h1 : ∀ q, opOn A B (farTurn unitJ q) = farTurn unitI (opOn A B q))
    (h2 : ∀ q, opOn A B (opOn A B (farTurn unitK q)) = farTurn unitI (opOn A B (opOn A B q))) (q : Num4) :
    opOn A B (farTurn unitK q) = farTurn unitJ (opOn A B q) := by
  obtain ⟨Ar, Ax, Ay, Az⟩ := A
  obtain ⟨Br, Bx, By, Bz⟩ := B
  have e1 := h1 ⟨1, 0, 0, 0⟩
  simp [opOn, cmul, nadd, farTurn, unitI, unitJ, qmul] at e1
  obtain ⟨a1, a2, a3, a4⟩ := e1
  have hBr : Br = -Ax := by linarith
  have hBx : Bx = Ar := by linarith
  have hBy : By = Az := by linarith
  have hBz : Bz = -Ay := by linarith
  subst Br Bx By Bz
  have e2 := h2 ⟨1, 0, 0, 0⟩
  simp [opOn, cmul, nadd, farTurn, unitI, unitK, qmul] at e2
  obtain ⟨b1, b2, b3, b4⟩ := e2
  have s1 : (Ay - Ar) ^ 2 - (Az - Ax) ^ 2 = 0 := by nlinarith
  have s2 : (Ay - Ar) * (Az - Ax) = 0 := by nlinarith
  have s3 : (Ay - Ar) ^ 4 = 0 := by
    linear_combination (Ay - Ar) ^ 2 * s1 + (Ay - Ar) * (Az - Ax) * s2
  have hy : Ay - Ar = 0 := pow_eq_zero_iff (by norm_num) |>.mp s3
  have s4 : (Az - Ax) ^ 2 = 0 := by
    have : Ay = Ar := by linarith
    subst this
    linear_combination -s1
  have hz : Az - Ax = 0 := pow_eq_zero_iff (by norm_num) |>.mp s4
  have hy' : Ay = Ar := by linarith
  have hz' : Az = Ax := by linarith
  subst hy' hz'
  ext <;> simp [opOn, cmul, nadd, farTurn, unitJ, unitK, qmul] <;> ring

/-- **7. The tick rule, derived.** A coin that adds as numbers add where ways meet, that moves one way of a joint and
leaves the other as it was, and that makes the next axis present (the next axis's turn, carried through one tick, is
the present axis's turn, and the turn of the axis after next, carried through two, is too) gives the grid's tick,
times the Gaussian number it gives the unit on the heading with the axis. -/
theorem the_tick_rule_from_sums_one_way_and_the_next_axis_made_present (f : Num4 → Num4)
    (hadd : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (J : Joint2 → Joint2) (hJ : ∀ a b, J (pairOf a b) = pairOf (f a) b)
    (hF1 : ∀ q, f (farTurn unitJ q) = farTurn unitI (f q))
    (hF2 : ∀ q, f (f (farTurn unitK q)) = farTurn unitI (f (f q))) (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    tickWith f k ψ p = cmul (f ⟨1, 0, 0, 0⟩).r (f ⟨1, 0, 0, 0⟩).x (tickField k ψ p) := by
  have hk := a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock f J hJ
  have hf : f = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) :=
    funext (a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way f hadd hk)
  have h1' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (farTurn unitJ q) =
      farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q) := by
    intro q
    have := hF1 q
    rw [hf] at this
    exact this
  have h2' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
      (farTurn unitK q)) = farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
      (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q)) := by
    intro q
    have := hF2 q
    rw [hf] at this
    exact this
  have h3 := two_ticks_that_make_the_axis_after_next_present_carry_its_turn_to_the_next_axiss_at_one
    (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h2'
  have h3' : ∀ q, f (farTurn unitK q) = farTurn unitJ (f q) := by
    intro q
    have := h3 q
    rw [← hf] at this
    exact this
  exact the_tick_rule_a_tick_whose_coin_goes_with_sums_and_the_knock_and_lays_the_number_along_the_next_axis_is_the_grids_tick_times_a_number
    f hadd hk hF1 h3' k ψ p

/-- 8. The least nonzero such coin gives the unit on the heading with the axis a number of weight two, and its
Gaussian number is then 1, i, minus 1 or minus i: the relay up to a power of the knock. -/
theorem the_least_such_coin_is_the_relay_up_to_a_power_of_the_knock (f : Num4 → Num4)
    (hadd : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (J : Joint2 → Joint2) (hJ : ∀ a b, J (pairOf a b) = pairOf (f a) b)
    (hF1 : ∀ q, f (farTurn unitJ q) = farTurn unitI (f q))
    (hF2 : ∀ q, f (f (farTurn unitK q)) = farTurn unitI (f (f q)))
    (hne : f ⟨1, 0, 0, 0⟩ ≠ ⟨0, 0, 0, 0⟩) (hw : weight (f ⟨1, 0, 0, 0⟩) ≤ 2) :
    let c1 := (f ⟨1, 0, 0, 0⟩).r
    let c2 := (f ⟨1, 0, 0, 0⟩).x
    (c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1) ∨ (c1 = -1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = -1) := by
  intro c1 c2
  have hk := a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock f J hJ
  have hf : f = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) :=
    funext (a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way f hadd hk)
  have h1' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (farTurn unitJ q) =
      farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q) := by
    intro q
    have := hF1 q
    rw [hf] at this
    exact this
  have h2' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
      (farTurn unitK q)) = farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
      (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q)) := by
    intro q
    have := hF2 q
    rw [hf] at this
    exact this
  have h3 := two_ticks_that_make_the_axis_after_next_present_carry_its_turn_to_the_next_axiss_at_one
    (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h2'
  have e := a_coin_that_lays_the_number_along_the_next_axis_is_the_relay_times_a_number
    (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h3 ⟨1, 0, 0, 0⟩
  rw [← hf] at e
  have hw' := hw
  rw [e] at hw'
  simp [weight, cmul, APFPaper6.MarkWorld.relay] at hw'
  have hpos : 0 < c1 ^ 2 + c2 ^ 2 := by
    by_contra hle
    have z1 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    have z2 : c2 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    apply hne
    rw [e]
    ext <;> simp [cmul, APFPaper6.MarkWorld.relay, c1, c2] at z1 z2 ⊢ <;> simp [z1, z2]
  apply the_least_weight_coins_are_the_relay_up_to_a_power_of_the_knock
  nlinarith

end APFOne.TickRuleDerived
