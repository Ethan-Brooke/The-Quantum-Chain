/-
name: APFBuilder_changed_over_with_only_ring_names_changing_gives_the_same_way_round_and_with_a_mirror_allowed_it_gives_nothing
title: Changed over with only the ring names changing gives the same way round, and with a mirror allowed it gives nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/596 to 598, 21 December 2026; research, carried under record 196. Definitions are
 placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. If changing the two over changes only ring names, but for one fixed turn, and a turn of the first turns the whole by
    s, then a turn of the second turns the whole by s. The hand is not said.
 2. If every number may also be read the other way round, the opposite pairing passes, so the way round is not given.
 3. A plain pair on two rings is not its change-over, nor the negative of it. Sums of either sign meet 1's condition.
 4. A joint of two rings, the opposite pairing beside its mirror, passes 1's condition; no one turn of it is the first's.
note: The author's meaning is the first (record 244). The exchange sign is not ruled, and nothing here bears on it.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_ThreeReadingsOfTwoOccupantsChangedOver

set_option autoImplicit false

namespace Builder.WhichIsWhich597

variable {n : ℕ}

/-- The same-way pairing meets it. -/
theorem same_changed_over (a b : Held n) : same b a = renamed (same a b) := by
  funext k j; simp only [same, renamed]; ring

/-- The opposite pairing does not. -/
theorem opposite_does_not : ∃ a b : Held 1, opposite b a ≠ renamed (opposite a b) := by
  refine ⟨fun _ => 1, fun _ => iG, fun h => ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  revert h0; simp only [opposite, renamed]; decide

/-- **What the middle reading gives.** Take any rule that gives one number for each pair of rings. If changing the two over
changes only the ring names, and turns the whole by one fixed `c` at most, and a turn of the first turns the whole by `s`,
then a turn of the second turns the whole by the same `s`. Whether `s` is the quarter turn or the quarter turn back is not
said. -/
theorem same_way_round (B : Held n → Held n → Table n) (c : GaussianInt)
    (hex : ∀ a b k j, B b a k j = c * renamed (B a b) k j)
    (s : GaussianInt) (h1 : ∀ a b k j, B (turn a) b k j = s * B a b k j) :
    ∀ a b k j, B a (turn b) k j = s * B a b k j := by
  intro a b k j
  rw [hex (turn b) a, hex b a, renamed, renamed, h1]; ring

/-- The opposite pairing meets the weak reading, for every two occupants. -/
theorem opposite_changed_over (a b : Held n) : opposite b a = mirror (renamed (opposite a b)) := by
  funext k j; simp only [opposite, renamed, mirror, star_mul', star_star]; ring

/-- And there a turn of the first and a turn of the second go opposite ways. So the weak reading does not give the way
round. -/
theorem opposite_turns (a b : Held n) (k j : Fin n) :
    opposite (turn a) b k j = iG * opposite a b k j ∧ opposite a (turn b) k j = -iG * opposite a b k j := by
  have h : star iG = -iG := by decide
  constructor
  · simp only [opposite, turn]; ring
  · simp only [opposite, turn, star_mul', h]; ring

/-- Two occupants on two rings, paired the same way round, are not one table with their change-over, nor its negative. So the
strong reading is more than the picture gives. -/
theorem same_is_not_strong : ∃ a b : Held 2, same b a ≠ same a b ∧ same b a ≠ fun k j => -same a b k j := by
  refine ⟨![1, 0], ![0, 1], fun h => ?_, fun h => ?_⟩
  · have h0 := congrFun (congrFun h 0) 1; revert h0; simp [same]
  · have h0 := congrFun (congrFun h 0) 1; revert h0; simp [same]

theorem either_sign (e : GaussianInt) (he : e * e = 1) (a b : Held n) :
    joined e b a = fun k j => e * joined e a b k j := by
  funext k j
  simp only [joined]
  linear_combination (-(b k * a j)) * he

/-- And both signs meet the middle reading as they stand. So the middle reading says nothing of the sign. -/
theorem joined_changed_over (e : GaussianInt) (a b : Held n) : joined e b a = renamed (joined e a b) := by
  funext k j; simp only [joined, renamed]; ring

/-- Changing the two over changes only the names of the joint's two rings. No number changes. -/
theorem doubled_changed_over (a b : GaussianInt) : doubled b a = fun r => doubled a b (1 - r) := by
  funext r; fin_cases r <;> simp [doubled]

/-- But no one turn of the whole is the turn of the first. -/
theorem doubled_has_no_turn_of_the_whole :
    ¬ ∃ s : GaussianInt, ∀ a b r, doubled (iG * a) b r = s * doubled a b r := by
  rintro ⟨s, h⟩
  have h0 := h 1 1 0
  have h1 := h 1 1 1
  simp only [doubled, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, star_one] at h0 h1
  rw [← h0] at h1
  revert h1; decide

end Builder.WhichIsWhich597
