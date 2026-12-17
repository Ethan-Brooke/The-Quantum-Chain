/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 723; research, record 196)
name: APFOne_the_tick_rule_derived_a_coin_that_goes_with_sums_and_the_knock_and_lays_a_ways_number_along_the_next_axis_is_the_relay_times_a_gaussian_number_least_the_relay_up_to_the_knock
title: The tick rule derived: a coin that goes with sums and the knock and lays a way's number along the next axis
 is the relay times a Gaussian number; the least is the relay up to the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:42 Pacific: "derive the tic rule". Built on the grid's product
 (row 425; the three units are the axes' quarter turns, record 120), the grid's relay and tick
 (Def_APFPaper6_MarkAndMaking, Def_APFPaper6_MarksOnTheGrid) and record 208 (a making draws the mark of its axis and
 side).
status: PROVED (standard axioms), on the readings named in the note.
statement: in words. A way's number has four whole parts, read as two Gaussian numbers: a on the heading with the
 present axis, b on the heading against it. The grid's product turns it from the near side (the unit times the
 number) or from the far side (the number times the unit).
 1. The knock is the first unit from the near side: it turns both parts by i.
 2. Every turn from the far side goes with the knock; the second unit from the near side does not. So turns of
    the axes that go with the knock act from the far side.
 3. From the far side, the first unit turns a by i and b by minus i (the two headings are its two eigen-directions);
    the second takes (a, b) to (minus b, a); the third takes (a, b) to (i b, i a).
 4. The relay lays the number along the next axis: it carries the second axis's turn to the first's place, the
    third's to the second's, and the first's to the third's.
 5. A map of a way's number that goes with sums goes with whole multiples; if it also goes with the knock, it is
    an operation on a way: the first part times what it gives the unit on the heading with the axis, plus the
    second part times what it gives the unit against it. Such a coin that carries the second axis's turn to the
    first's place and the third's to the second's is the relay times a Gaussian number.
 6. Three relays are the number times 2 + 2i: laid along the three axes in turn, the number comes back laid on the
    first.
 7. The relay times c multiplies a number's weight by twice c's weight. The least nonzero is where c is a unit, 1, i,
    minus 1 or minus i; and the coin i is the knock. So the least such coin is the relay up to a power of the knock.
 8. The grid's tick is the tick with the relay as its coin, and any tick whose coin goes with sums and the knock
    and lays the number along the next axis is the grid's tick times a Gaussian number.
note: What is derived, and on what. The coin of the tick is fixed up to a Gaussian number (5, 8), and at least
 weight up to a power of the knock (7), which no record sees. The shift, the part on the heading with the axis taken
 from the place behind and the part against it from the place ahead, is record 208's: each part moves one mark of
 its side. It rests on: the grid's product (row 425, record 120); the knock as the common quarter turn (1, a
 theorem); three readings, not ruled: (T0) the axes' turns go with the knock, which then puts them on the far side
 (2, 3; agreeing, Sib's row 434: a unit from the far side is a naming of a context's two rings, and the knock
 passes through it); (T1) a tick lays the number along the next axis, its coin carrying the next axis's turn to the present
 axis's place (the relay's own name in the grid world, "the number as laid along the next axis"); (T2) the coin goes
 with sums and the knock (the author, 20 November 13:10 HST: numbers multiply along a way and add where ways
 meet); one convention, named
 and not counted: the hand, the axes taken in the order whose product gives the third from the first two; and least
 weight, to fix the Gaussian number up to the knock. The relay does not go with the far side; it carries each axis's
 turn to the next (4), as Sib's file of 3 December found part for part. Not shown: that whole numbers rather than
 another ring carry the number, or why the tick changes the axis at all (the context's cycle is the world's). Research row: not an
 installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheAxesTurnsOnAWaysNumberFromTheFarSideTheKnockFromTheNearSideAndATickWithAGivenCoin
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays

namespace APFOne.TickRule

/-- 1. The knock is the first unit from the near side: it turns both parts of a way's number by i. -/
theorem the_knock_is_the_first_unit_from_the_near_side (q : Num4) : nearTurn unitI q = quarter q := by
  ext <;> simp [nearTurn, unitI, qmul, quarter]

/-- 2. A turn from the far side goes with the knock. -/
theorem a_turn_from_the_far_side_goes_with_the_knock (u q : Num4) :
    farTurn u (quarter q) = quarter (farTurn u q) := by
  ext <;> simp [farTurn, qmul, quarter] <;> ring

/-- 2. The second unit from the near side does not go with the knock. -/
theorem the_second_unit_from_the_near_side_does_not_go_with_the_knock :
    nearTurn unitJ (quarter ⟨1, 0, 0, 0⟩) ≠ quarter (nearTurn unitJ ⟨1, 0, 0, 0⟩) := by
  intro h
  have := congrArg Num4.z h
  simp [nearTurn, unitJ, qmul, quarter] at this

/-- 3. On a way's two parts (a = r + i x on the heading with the present axis, b = y + i z against it), the
first unit from the far side turns a by i and b by minus i. -/
theorem the_first_unit_from_the_far_side_on_the_two_parts (q : Num4) :
    farTurn unitI q = ⟨-q.x, q.r, q.z, -q.y⟩ := by
  ext <;> simp [farTurn, unitI, qmul]

/-- 3. The second unit from the far side takes (a, b) to (minus b, a). -/
theorem the_second_unit_from_the_far_side_on_the_two_parts (q : Num4) :
    farTurn unitJ q = ⟨-q.y, -q.z, q.r, q.x⟩ := by
  ext <;> simp [farTurn, unitJ, qmul]

/-- 3. The third unit from the far side takes (a, b) to (i b, i a). -/
theorem the_third_unit_from_the_far_side_on_the_two_parts (q : Num4) :
    farTurn unitK q = ⟨-q.z, q.y, -q.x, q.r⟩ := by
  ext <;> simp [farTurn, unitK, qmul]

/-- 4. The relay carries the second axis's turn to the first's place, the third's to the second's, and the
first's to the third's: it lays the number along the next axis. -/
theorem the_relay_lays_the_number_along_the_next_axis (q : Num4) :
    APFPaper6.MarkWorld.relay (farTurn unitJ q) = farTurn unitI (APFPaper6.MarkWorld.relay q) ∧
      APFPaper6.MarkWorld.relay (farTurn unitK q) = farTurn unitJ (APFPaper6.MarkWorld.relay q) ∧
      APFPaper6.MarkWorld.relay (farTurn unitI q) = farTurn unitK (APFPaper6.MarkWorld.relay q) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [APFPaper6.MarkWorld.relay, farTurn, unitI, unitJ, unitK, qmul] <;> ring

/-- 5. A map of a way's number that goes with sums goes with whole multiples. -/
theorem a_map_that_goes_with_sums_goes_with_whole_multiples (f : Num4 → Num4)
    (hadd : ∀ p q, f (nadd p q) = nadd (f p) (f q)) (v : Num4) (n : ℤ) :
    f (cmul n 0 v) = cmul n 0 (f v) := by
  have h0 : f ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    have h := hadd ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    simp only [nadd, add_zero] at h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    simp only at hr hx hy hz
    ext <;> simp <;> linarith
  refine Int.induction_on n ?_ ?_ ?_
  · have e : cmul 0 0 v = ⟨0, 0, 0, 0⟩ := by ext <;> simp [cmul]
    rw [e, h0]
    ext <;> simp [cmul]
  · intro i ih
    have e : cmul ((i : ℤ) + 1) 0 v = nadd (cmul i 0 v) v := by
      ext <;> simp [cmul, nadd] <;> ring
    rw [e, hadd, ih]
    ext <;> simp [cmul, nadd] <;> ring
  · intro i ih
    have e : cmul (-(i : ℤ)) 0 v = nadd (cmul (-(i : ℤ) - 1) 0 v) v := by
      ext <;> simp [cmul, nadd] <;> ring
    have h := hadd (cmul (-(i : ℤ) - 1) 0 v) v
    rw [← e, ih] at h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    simp only [cmul, nadd] at hr hx hy hz
    ext <;> simp only [cmul] <;> linarith

/-- 5. **A map of a way's number that goes with sums and the knock is an operation on a way**: it sends the
number to its first part times what it gives the unit on the heading with the axis, plus its second part times
what it gives the unit on the heading against it. -/
theorem a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way (f : Num4 → Num4)
    (hadd : ∀ p q, f (nadd p q) = nadd (f p) (f q)) (hk : ∀ q, f (quarter q) = quarter (f q)) (q : Num4) :
    f q = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q := by
  have hm := a_map_that_goes_with_sums_goes_with_whole_multiples f hadd
  have e : f q = f (nadd (nadd (cmul q.r 0 ⟨1, 0, 0, 0⟩) (quarter (cmul q.x 0 ⟨1, 0, 0, 0⟩)))
      (nadd (cmul q.y 0 ⟨0, 0, 1, 0⟩) (quarter (cmul q.z 0 ⟨0, 0, 1, 0⟩)))) := by
    congr 1
    ext <;> simp [cmul, nadd, quarter]
  rw [e, hadd, hadd, hadd, hk, hk, hm, hm, hm, hm]
  ext <;> simp [opOn, cmul, nadd, quarter] <;> ring

/-- **5. Any coin that does so is the relay times a Gaussian number.** A map of a way's number that goes with sums
and the knock (`opOn A B`) and carries the second axis's turn to the first's place and the third's to the second's
is the relay, times the Gaussian number it gives the first heading. -/
theorem a_coin_that_lays_the_number_along_the_next_axis_is_the_relay_times_a_number (A B : Num4)
    (h1 : ∀ q, opOn A B (farTurn unitJ q) = farTurn unitI (opOn A B q))
    (h2 : ∀ q, opOn A B (farTurn unitK q) = farTurn unitJ (opOn A B q)) (q : Num4) :
    opOn A B q = cmul A.r A.x (APFPaper6.MarkWorld.relay q) := by
  obtain ⟨Ar, Ax, Ay, Az⟩ := A
  obtain ⟨Br, Bx, By, Bz⟩ := B
  have e1 := h1 ⟨1, 0, 0, 0⟩
  have e2 := h2 ⟨1, 0, 0, 0⟩
  simp [opOn, cmul, nadd, farTurn, unitI, unitJ, unitK, qmul] at e1 e2
  obtain ⟨a1, a2, a3, a4⟩ := e1
  obtain ⟨b1, b2, b3, b4⟩ := e2
  have hBr : Br = -Ax := by linarith
  have hBx : Bx = Ar := by linarith
  have hBy : By = Ax := by linarith
  have hBz : Bz = -Ar := by linarith
  have hAy : Ay = Ar := by linarith
  have hAz : Az = Ax := by linarith
  subst hBr hBx hBy hBz hAy hAz
  ext <;> simp only [opOn, cmul, nadd, APFPaper6.MarkWorld.relay] <;> ring

/-- 6. Three relays are the number times 2 + 2i: laid along the three axes in turn, the number comes back laid on
the first. -/
theorem three_relays_are_the_number_times_two_plus_two_i (q : Num4) :
    APFPaper6.MarkWorld.relay (APFPaper6.MarkWorld.relay (APFPaper6.MarkWorld.relay q)) = cmul 2 2 q := by
  ext <;> simp [APFPaper6.MarkWorld.relay, cmul] <;> ring

/-- 7. The weight of such a coin: the relay times c multiplies a number's weight by twice c's weight. -/
theorem the_weight_of_the_relay_times_a_number (c1 c2 : ℤ) (q : Num4) :
    weight (cmul c1 c2 (APFPaper6.MarkWorld.relay q)) = 2 * (c1 ^ 2 + c2 ^ 2) * weight q := by
  simp [weight, cmul, APFPaper6.MarkWorld.relay]
  ring

/-- 7. The least weight a nonzero such coin can give is twice the number's, and only where c is one of the four
units, 1, i, minus 1, minus i: the relay up to a power of the knock. -/
theorem the_least_weight_coins_are_the_relay_up_to_a_power_of_the_knock (c1 c2 : ℤ) (h : c1 ^ 2 + c2 ^ 2 = 1) :
    (c1 = 1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = 1) ∨ (c1 = -1 ∧ c2 = 0) ∨ (c1 = 0 ∧ c2 = -1) := by
  have h1 : -1 ≤ c1 ∧ c1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg c2, sq_nonneg (c1 + 1), sq_nonneg (c1 - 1)]
  have h2 : -1 ≤ c2 ∧ c2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg c1, sq_nonneg (c2 + 1), sq_nonneg (c2 - 1)]
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  interval_cases c1 <;> interval_cases c2 <;> simp_all

/-- 7. The knock is the coin c = i. -/
theorem the_coin_i_is_the_knock (q : Num4) : cmul 0 1 q = quarter q := by
  ext <;> simp [cmul, quarter]

/-- 8. The grid's tick is the tick with the relay for its coin. -/
theorem the_grids_tick_is_the_tick_with_the_relay (k : Fin 3) (ψ : V3 → Num4) :
    tickField k ψ = tickWith APFPaper6.MarkWorld.relay k ψ := rfl

/-- 8. **The tick rule, derived up to a Gaussian number.** A tick along an axis whose coin goes with sums and the
knock and lays the number along the next axis is the grid's tick, times the Gaussian number the coin gives the first
heading. -/
theorem a_tick_whose_coin_lays_the_number_along_the_next_axis_is_the_grids_tick_times_a_number (A B : Num4)
    (h1 : ∀ q, opOn A B (farTurn unitJ q) = farTurn unitI (opOn A B q))
    (h2 : ∀ q, opOn A B (farTurn unitK q) = farTurn unitJ (opOn A B q)) (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    tickWith (opOn A B) k ψ p = cmul A.r A.x (tickField k ψ p) := by
  simp only [tickWith, tickField,
    a_coin_that_lays_the_number_along_the_next_axis_is_the_relay_times_a_number A B h1 h2]
  ext <;> simp [cmul]

/-- 8. **The tick rule, derived up to a Gaussian number.** A tick along an axis whose coin goes with sums and the
knock and lays the number along the next axis is the grid's tick, times the Gaussian number the coin gives the
unit on the heading with the axis. -/
theorem the_tick_rule_a_tick_whose_coin_goes_with_sums_and_the_knock_and_lays_the_number_along_the_next_axis_is_the_grids_tick_times_a_number
    (f : Num4 → Num4) (hadd : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (hk : ∀ q, f (quarter q) = quarter (f q))
    (h1 : ∀ q, f (farTurn unitJ q) = farTurn unitI (f q))
    (h2 : ∀ q, f (farTurn unitK q) = farTurn unitJ (f q)) (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    tickWith f k ψ p = cmul (f ⟨1, 0, 0, 0⟩).r (f ⟨1, 0, 0, 0⟩).x (tickField k ψ p) := by
  have hf : f = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) :=
    funext (a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way f hadd hk)
  have h1' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (farTurn unitJ q) =
      farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q) := by
    intro q
    have := h1 q
    rw [hf] at this
    exact this
  have h2' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (farTurn unitK q) =
      farTurn unitJ (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q) := by
    intro q
    have := h2 q
    rw [hf] at this
    exact this
  have key := a_tick_whose_coin_lays_the_number_along_the_next_axis_is_the_grids_tick_times_a_number
    (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h2' k ψ p
  rw [← hf] at key
  exact key

end APFOne.TickRule
