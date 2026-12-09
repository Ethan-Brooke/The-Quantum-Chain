/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFB06_on_a_square_of_readings_of_a_pair_every_five_lines_can_be_held_all_six_cannot_and_the_singlet_holds_the_pair_opposed_along_each_axis_with_each_member_raw
title: On a square of nine readings of a pair: the rows and the columns count the same readings; every five of the six lines can be held together and all six cannot; the singlet's records hold the pair opposed along each axis with every reading of a member raw; and with them either of the two other columns can be held but not both
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:03 Pacific (see
 Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair). A direction. No ruling. The Peres-Mermin square
 (Peres 1990, Mermin 1990), on general knowledge. Abramsky, Mansfield and Barbosa (QPL 2011): non-locality
 and contextuality are obstructions to a global section, the square among their examples.
 NOTE_gauge_on_the_occupant_2026-11-14, item 3: the stronger raw form "needs record sets that cannot all be
 kept together"; and the pull-back seat's Triangle world, which "does not occur for sharp, pairwise
 compatible quantum tests". NOTE_builder_pass224 section 4.
status: Every statement is about the SUPPLIED square of Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair.
 Nothing is derived from the inputs. The readings are yes or no; the square says nothing of amplitudes,
 weights or how often a value is found. That a line's three readings can be read together, and that a
 reading's value is the line's, is quantum form on general knowledge and is not typed here.
statement: in words.
 1. The three rows and the three columns count the same nine readings.
 2. No state is allowed by all six lines.
 3. Every five of the six lines can be held together.
 4. The singlet's records can be held, and hold the pair opposed along X, along Z and along Y.
 5. With them, the two members are held opposed along X and along Z.
 6. With them, every reading of a single member, and each mixed reading, is raw.
 7. With them, the two members are joint by the tie along X, and along Z.
 8. With them, either of the two other columns can be held, and not both.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair
import Theorems.Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFPaper1.RecordOccupant

namespace APFB06.ByTheTie.Square

/-- 1. The three rows and the three columns count the same nine readings. -/
theorem the_rows_and_the_columns_count_the_same_nine_readings (x : SqS) :
    xor (xor (linePar true 0 x) (linePar true 1 x)) (linePar true 2 x) =
      xor (xor (linePar false 0 x) (linePar false 1 x)) (linePar false 2 x) := by
  simp only [linePar, if_true, Bool.false_eq_true, if_false]
  generalize x (0, 0) = a; generalize x (0, 1) = b; generalize x (0, 2) = c
  generalize x (1, 0) = d; generalize x (1, 1) = e; generalize x (1, 2) = f
  generalize x (2, 0) = g; generalize x (2, 1) = h; generalize x (2, 2) = i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases i <;> rfl

theorem lines_all (x : SqS) (hx : x ∈ allowed allowsSq lines) :
    linePar true 0 x = false ∧ linePar true 1 x = false ∧ linePar true 2 x = false ∧
      linePar false 0 x = false ∧ linePar false 1 x = false ∧ linePar false 2 x = true :=
  ⟨hx (.line true 0) (by decide), hx (.line true 1) (by decide), hx (.line true 2) (by decide),
    hx (.line false 0) (by decide), hx (.line false 1) (by decide), hx (.line false 2) (by decide)⟩

/-- 2. No state is allowed by all six lines. -/
theorem no_state_is_allowed_by_all_six_lines : allowed allowsSq lines = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨r0, r1, r2, c0, c1, c2⟩ := lines_all x hx
  have := the_rows_and_the_columns_count_the_same_nine_readings x
  rw [r0, r1, r2, c0, c1, c2] at this
  exact Bool.noConfusion this

/-- 3. Every five of the six lines can be held together. -/
theorem every_five_of_the_six_lines_can_be_held_together (r : SqRec) (hr : r ∈ lines) :
    (allowed allowsSq (lines.erase r)).Nonempty := by
  simp only [lines, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun p => decide (p = (0, 2)), fun r' hr' => by revert r'; decide⟩
  · exact ⟨fun p => decide (p = (1, 2)), fun r' hr' => by revert r'; decide⟩
  · exact ⟨fun p => decide (p = (2, 2)), fun r' hr' => by revert r'; decide⟩
  · exact ⟨fun p => decide (p = (0, 0) ∨ p = (0, 2)), fun r' hr' => by revert r'; decide⟩
  · exact ⟨fun p => decide (p = (0, 1) ∨ p = (0, 2)), fun r' hr' => by revert r'; decide⟩
  · exact ⟨fun _ => false, fun r' hr' => by revert r'; decide⟩

/-- Two states the singlet's records allow. -/
theorem the_singlets_records_allow_two_states :
    (fun p : Fin 3 × Fin 3 => decide (p.2 = 2 ∨ p.2 = 0)) ∈ allowed allowsSq singletHeld ∧
      (fun p : Fin 3 × Fin 3 => decide (p.2 = 2 ∨ p.2 = 1)) ∈ allowed allowsSq singletHeld :=
  ⟨fun r hr => by revert r; decide, fun r hr => by revert r; decide⟩

/-- 4. The singlet's records can be held, and hold the pair opposed along X, along Z and along Y. -/
theorem the_singlets_records_hold_the_pair_opposed_along_each_axis (k : Fin 3) :
    ReadingHeld allowsSq singletHeld (cell (k, 2)) true := by
  refine ⟨⟨_, the_singlets_records_allow_two_states.1⟩, fun x hx => ?_⟩
  fin_cases k
  · exact hx (.isTrue (0, 2)) (by decide)
  · exact hx (.isTrue (1, 2)) (by decide)
  · exact hx (.isTrue (2, 2)) (by decide)

/-- 5. With them, the two members are held opposed along X and along Z. -/
theorem with_the_singlets_records_the_members_are_held_opposed_along_X_and_along_Z :
    ReadingHeld allowsSq singletHeld (differ cell (0, 0) (0, 1)) true ∧
      ReadingHeld allowsSq singletHeld (differ cell (1, 0) (1, 1)) true := by
  have ne := the_singlets_records_allow_two_states.1
  refine ⟨⟨⟨_, ne⟩, fun x hx => ?_⟩, ⟨⟨_, ne⟩, fun x hx => ?_⟩⟩
  · have r0 : linePar true 0 x = false := hx (.line true 0) (by decide)
    have t : x (0, 2) = true := hx (.isTrue (0, 2)) (by decide)
    simp only [linePar, if_true, t] at r0
    show xor (x (0, 0)) (x (0, 1)) = true
    revert r0
    cases x (0, 0) <;> cases x (0, 1) <;> decide
  · have r1 : linePar true 1 x = false := hx (.line true 1) (by decide)
    have t : x (1, 2) = true := hx (.isTrue (1, 2)) (by decide)
    simp only [linePar, if_true, t] at r1
    show xor (x (1, 0)) (x (1, 1)) = true
    revert r1
    cases x (1, 0) <;> cases x (1, 1) <;> decide

/-- 6. With them, every reading of a single member, and each mixed reading, is raw. -/
theorem with_the_singlets_records_every_reading_off_the_last_column_is_raw (p : Fin 3 × Fin 3)
    (hp : p.2 ≠ 2) : NoSide cell allowsSq singletHeld p := by
  obtain ⟨h1, h2⟩ := the_singlets_records_allow_two_states
  obtain ⟨a, b⟩ := p
  fin_cases b
  · exact ⟨⟨_, h1, by simp [cell]⟩, ⟨_, h2, by simp [cell]⟩⟩
  · exact ⟨⟨_, h2, by simp [cell]⟩, ⟨_, h1, by simp [cell]⟩⟩
  · exact absurd rfl hp

/-- 7. With them, the two members are joint by the tie along X, and along Z. -/
theorem with_the_singlets_records_the_members_are_joint_by_the_tie_along_X_and_along_Z :
    JointByTheTie cell allowsSq singletHeld {(0, 0), (0, 1)} (differ cell (0, 0) (0, 1)) ∧
      JointByTheTie cell allowsSq singletHeld {(1, 0), (1, 1)} (differ cell (1, 0) (1, 1)) := by
  obtain ⟨hX, hZ⟩ := with_the_singlets_records_the_members_are_held_opposed_along_X_and_along_Z
  refine ⟨⟨fun x y h => ?_, ⟨fun _ => false, fun p => decide (p = (0, 0)), by decide⟩, ⟨true, hX⟩,
      fun d hd => ?_⟩, ⟨fun x y h => ?_, ⟨fun _ => false, fun p => decide (p = (1, 0)), by decide⟩,
      ⟨true, hZ⟩, fun d hd => ?_⟩⟩
  · have e0 : x (0, 0) = y (0, 0) := h (0, 0) (by simp)
    have e1 : x (0, 1) = y (0, 1) := h (0, 1) (by simp)
    show xor (x (0, 0)) (x (0, 1)) = xor (y (0, 0)) (y (0, 1))
    rw [e0, e1]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact with_the_singlets_records_every_reading_off_the_last_column_is_raw _
      (by decide)
  · have e0 : x (1, 0) = y (1, 0) := h (1, 0) (by simp)
    have e1 : x (1, 1) = y (1, 1) := h (1, 1) (by simp)
    show xor (x (1, 0)) (x (1, 1)) = xor (y (1, 0)) (y (1, 1))
    rw [e0, e1]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact with_the_singlets_records_every_reading_off_the_last_column_is_raw _
      (by decide)

/-- 8. With them, either of the two other columns can be held, and not both. -/
theorem with_the_singlets_records_either_other_column_can_be_held_and_not_both :
    (allowed allowsSq (insert (.line false 0) singletHeld)).Nonempty ∧
      (allowed allowsSq (insert (.line false 1) singletHeld)).Nonempty ∧
      allowed allowsSq (insert (.line false 0) (insert (.line false 1) singletHeld)) = ∅ := by
  refine ⟨⟨fun p => decide (p.2 = 2 ∨ p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 0)), fun r hr => by
      revert r; decide⟩,
    ⟨fun p => decide (p.2 = 2 ∨ p.2 = 0), fun r hr => by revert r; decide⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  have hsub : lines ⊆ insert (.line false 0) (insert (.line false 1) singletHeld) := by decide
  have : x ∈ allowed allowsSq lines := fun r hr => hx r (hsub hr)
  rw [no_state_is_allowed_by_all_six_lines] at this
  exact this

end APFB06.ByTheTie.Square
