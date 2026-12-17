/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_every_order_of_the_three_axes_is_the_trees_round_read_with_its_axes_relabelled_a_turn_of_the_grid_for_the_three_cyclic_orders
title: Every order of the three axes is the tree's round read with its axes relabelled, a turn of the grid for the
 three cyclic orders
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:32 Pacific: "Keep pushing on the loose threads here".
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. Relabelling the axes moves a place's step: the next place along pi k of a relabelled place is the relabelled
    next place along k; the same for the place before.
 2. So the grid's tick commutes with relabelling: a tick along pi k of a relabelled field is the relabelled tick
    along k.
 3. So ticks along pi 1, pi 2, then pi 0 of a relabelled field are the relabelled round.
 4. Every order of the three axes is pi 1, pi 2, pi 0 for one relabelling pi. So every order is the tree's round
    read with its axes relabelled.
 5. For the three cyclic orders (1 2 0, 2 0 1, 0 1 2) the relabelling is a cyclic shift of the axes, j to j + c: a
    turn of the grid about its body diagonal. Each of the other three, read backward, is a cyclic order: its
    relabelling exchanges two axes, a mirror.
note: By hand, not typed: a mirror reverses the order of the walk's three maps, so their product is the knock
 reversed, the mirror's hand (row 1646). So the order of the axes carries no content beyond a relabelling, and,
 for the three other orders, the hand. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_APlacesCountAlongEachAxisAPlaceAndAFieldReadWithTheirAxesRelabelledAndTicksAlongThreeAxesInAGivenOrder
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.AxisOrder

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.MarkGrid

theorem a_place_is_its_counts (p q : V3) (h : ∀ j, coord p j = coord q j) : p = q :=
  V3.ext (h 0) (h 1) (h 2)

theorem the_counts_of_a_place_with_given_counts (f : Fin 3 → ℤ) (j : Fin 3) : coord (ofCoord f) j = f j := by
  fin_cases j <;> rfl

theorem the_counts_of_a_relabelled_place (π : Equiv.Perm (Fin 3)) (p : V3) (j : Fin 3) :
    coord (relabelP π p) j = coord p (π.symm j) :=
  the_counts_of_a_place_with_given_counts _ j

theorem the_counts_of_the_next_place (k j : Fin 3) (p : V3) :
    coord (ahead k p) j = coord p j + if j = k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [ahead, coord]

theorem the_counts_of_the_place_before (k j : Fin 3) (p : V3) :
    coord (behind k p) j = coord p j - if j = k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [behind, coord]

/-- 1. The next place along π k of a relabelled place is the relabelled next place along k. -/
theorem relabelling_moves_the_next_place (π : Equiv.Perm (Fin 3)) (k : Fin 3) (p : V3) :
    ahead (π k) (relabelP π p) = relabelP π (ahead k p) := by
  apply a_place_is_its_counts
  intro j
  rw [the_counts_of_the_next_place, the_counts_of_a_relabelled_place, the_counts_of_a_relabelled_place,
    the_counts_of_the_next_place]
  simp [Equiv.symm_apply_eq]

/-- 1. The place before along π k of a relabelled place is the relabelled place before along k. -/
theorem relabelling_moves_the_place_before (π : Equiv.Perm (Fin 3)) (k : Fin 3) (p : V3) :
    behind (π k) (relabelP π p) = relabelP π (behind k p) := by
  apply a_place_is_its_counts
  intro j
  rw [the_counts_of_the_place_before, the_counts_of_a_relabelled_place, the_counts_of_a_relabelled_place,
    the_counts_of_the_place_before]
  simp [Equiv.symm_apply_eq]

/-- 2. The grid's tick commutes with relabelling the axes. -/
theorem the_grids_tick_commutes_with_relabelling_the_axes (π : Equiv.Perm (Fin 3)) (k : Fin 3) (ψ : V3 → Num4) :
    tickField (π k) (relabelF π ψ) = relabelF π (tickField k ψ) := by
  funext p
  have hb : relabelP π.symm (behind (π k) p) = behind k (relabelP π.symm p) := by
    have := relabelling_moves_the_place_before π.symm (π k) p
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have ha : relabelP π.symm (ahead (π k) p) = ahead k (relabelP π.symm p) := by
    have := relabelling_moves_the_next_place π.symm (π k) p
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  simp only [tickField, relabelF, hb, ha]

/-- 3. Ticks along π 1, π 2, then π 0 of a relabelled field are the relabelled round. -/
theorem ticks_along_the_relabelled_axes_are_the_relabelled_round (π : Equiv.Perm (Fin 3)) (ψ : V3 → Num4) :
    orderRound (π 1) (π 2) (π 0) (relabelF π ψ) = relabelF π (orderRound 1 2 0 ψ) := by
  simp only [orderRound, the_grids_tick_commutes_with_relabelling_the_axes]

theorem the_trees_round_is_ticks_along_the_second_axis_the_third_then_the_first (ψ : V3 → Num4) :
    APFOne.RoundWalk.roundTicks ψ = orderRound 1 2 0 ψ := rfl

/-- 4. Every order of the three axes is π 1, π 2, π 0 for one relabelling π. -/
theorem every_order_of_the_three_axes_comes_from_a_relabelling (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : ∃ π : Equiv.Perm (Fin 3), π 1 = a ∧ π 2 = b ∧ π 0 = c := by
  have hinj : Function.Injective (![c, a, b] : Fin 3 → Fin 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, rfl, rfl⟩

/-- 4. And only one. -/
theorem a_relabelling_is_fixed_by_where_it_sends_the_three_axes (π π' : Equiv.Perm (Fin 3)) (h1 : π 1 = π' 1)
    (h2 : π 2 = π' 2) (h0 : π 0 = π' 0) : π = π' := by
  ext j
  fin_cases j
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2

/-- 4. So every order of the three axes is the tree's round read with its axes relabelled. -/
theorem every_order_of_the_three_axes_is_the_trees_round_read_with_its_axes_relabelled (a b c : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ π : Equiv.Perm (Fin 3), ∀ ψ : V3 → Num4,
      orderRound a b c ψ = relabelF π (APFOne.RoundWalk.roundTicks (relabelF π.symm ψ)) := by
  obtain ⟨π, h1, h2, h0⟩ := every_order_of_the_three_axes_comes_from_a_relabelling a b c hab hbc hac
  refine ⟨π, fun ψ => ?_⟩
  have hψ : relabelF π (relabelF π.symm ψ) = ψ := by
    funext p
    simp only [relabelF, Equiv.symm_symm]
    congr 1
    apply a_place_is_its_counts
    intro j
    rw [the_counts_of_a_relabelled_place, the_counts_of_a_relabelled_place, Equiv.symm_apply_apply]
  rw [the_trees_round_is_ticks_along_the_second_axis_the_third_then_the_first,
    ← ticks_along_the_relabelled_axes_are_the_relabelled_round, hψ, h1, h2, h0]

/-- 5. The three cyclic orders are exactly those whose relabelling is a cyclic shift of the axes, j to j + c. -/
theorem the_cyclic_orders_are_those_whose_relabelling_is_a_cyclic_shift :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (((a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) ∨ (a, b, c) = (0, 1, 2)) ↔ (a = 1 + c ∧ b = 2 + c)) := by
  decide

/-- 5. Each of the other three orders, read backward, is a cyclic order: a cyclic order with two axes
exchanged. -/
theorem each_other_order_reversed_is_cyclic :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → ¬ (a = 1 + c ∧ b = 2 + c) →
      ((c, b, a) = (1, 2, 0) ∨ (c, b, a) = (2, 0, 1) ∨ (c, b, a) = (0, 1, 2)) := by
  decide

/-- 5. And the relabelling of each of the other three fixes one axis and exchanges the other two: a mirror. -/
theorem the_relabelling_of_each_other_order_fixes_one_axis_and_exchanges_the_other_two :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → ¬ (a = 1 + c ∧ b = 2 + c) →
      ((a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1)) := by
  decide

end APFSib.AxisOrder
