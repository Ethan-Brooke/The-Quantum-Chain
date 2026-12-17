/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_with_C_dropped_eight_is_still_the_least_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_and_has_the_half_turn
title: With C dropped, eight is still the least: no network of seven marks or fewer halves, is read by two marks in
 quarter turns and has the half turn, however many marks turn in a step
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16 Pacific, "Do both" (a direction; not a ruling), on the builder's
 second question in his audit of record 201: with C dropped, is eight still the least under A, B, Q and S. Used:
 this packet's first and sixth definition files, the search-without-C theorem file, and the half turn's and the
 least's theorem files.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. C (one mark turns at a time) is dropped throughout.
 1. For seven marks or fewer the search without C finds nothing (searchNext_eq_false_of_le_seven). The kernel
    runs it: for six or fewer at once, for seven in three parts (searchFrom_seven_part_one, _two, _three), so
    that no one run holds more than about 3.3 GB; the kernel also checks that the three parts are all the lists.
 2. No network of seven marks or fewer halves, is read by two marks in quarter turns and has the counts two knocks
    on (no_network_of_seven_marks_or_fewer_without_C_with_the_counts).
 3. So none has the half turn (no_network_of_seven_marks_or_fewer_without_C_with_the_half_turn), nor the first
    and third held states alike, which under A is the half turn
    (no_network_of_seven_marks_or_fewer_without_C_with_the_first_and_third_alike).
 4. E4 halves, is read by two marks in quarter turns and has the half turn (e4_meets_A_B_Q_and_S). So eight is the
    least with C dropped (eight_is_the_least_without_C).
note: So C is not what makes eight the least: A, B, Q and S do it alone. C still does work elsewhere: with C,
 under crosses over at most two things, E4 is the only eight (e4_is_the_only_eight); that is not claimed here
 without C. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_search_without_C_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_and_has_the_counts_however_many_marks_turn_in_a_step
import Theorems.Thm_APFSib_the_half_turn_is_one_renaming_of_the_drawing_taking_the_first_held_state_to_the_third_the_two_moments_at_one_input_alike
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. Running the search over two lists in turn is running it over both. -/
theorem searchFrom_append (n : ℕ) (l1 l2 : List (List ℕ)) :
    searchFrom n (l1 ++ l2) = (searchFrom n l1 || searchFrom n l2) := by
  unfold searchFrom
  rw [List.any_append]

/-- 1. For six marks or fewer the search without C finds nothing (run by the kernel). -/
theorem searchNext_eq_false_of_le_six : ∀ n, n ≤ 6 → searchNext n = false := by
  intro n hn
  interval_cases n
  all_goals decide +kernel

/-- 1. Seven marks, first part: the other three ways begin 0, 0 (run by the kernel). -/
theorem searchFrom_seven_part_one :
    searchFrom 7 (((sortedLists 1 0).map (0 :: ·)).map (0 :: ·)) = false := by
  decide +kernel

/-- 1. Seven marks, second part: they begin 0 and then more than 0 (run by the kernel). -/
theorem searchFrom_seven_part_two :
    searchFrom 7 (((List.range' 1 15).flatMap fun Q => (sortedLists 1 Q).map (Q :: ·)).map (0 :: ·)) =
      false := by
  decide +kernel

/-- 1. Seven marks, third part: they begin with more than 0 (run by the kernel). -/
theorem searchFrom_seven_part_three :
    searchFrom 7 ((List.range' 1 15).flatMap fun P => (sortedLists 2 P).map (P :: ·)) = false := by
  decide +kernel

/-- 1. The three parts are all the sorted lists of three other ways (checked by the kernel). -/
theorem sortedLists_three_in_three_parts :
    sortedLists 3 0 = (((sortedLists 1 0).map (0 :: ·)).map (0 :: ·) ++
      (((List.range' 1 15).flatMap fun Q => (sortedLists 1 Q).map (Q :: ·)).map (0 :: ·))) ++
      ((List.range' 1 15).flatMap fun P => (sortedLists 2 P).map (P :: ·)) := by
  decide +kernel

/-- 1. For seven marks the search without C finds nothing. -/
theorem searchNext_seven : searchNext 7 = false := by
  unfold searchNext
  rw [show 7 - 4 = 3 from rfl, sortedLists_three_in_three_parts, searchFrom_append, searchFrom_append,
    searchFrom_seven_part_one, searchFrom_seven_part_two, searchFrom_seven_part_three]
  rfl

/-- 1. For seven marks or fewer the search without C finds nothing. -/
theorem searchNext_eq_false_of_le_seven : ∀ n, n ≤ 7 → searchNext n = false := by
  intro n hn
  rcases Nat.lt_or_ge n 7 with h | h
  · exact searchNext_eq_false_of_le_six n (by omega)
  · rw [show n = 7 by omega]
    exact searchNext_seven

/-- 2. No network of seven marks or fewer meets A, B, Q and the counts two knocks on, with C dropped. -/
theorem no_network_of_seven_marks_or_fewer_without_C_with_the_counts {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hS : SameCountsTwoKnocksOn h) : False := by
  have h1 := searchNext_finds w h p q hA hB hQ hS
  rw [searchNext_eq_false_of_le_seven n hn] at h1
  exact Bool.false_ne_true h1

/-- 3. No network of seven marks or fewer meets A, B, Q and S, with C dropped. -/
theorem no_network_of_seven_marks_or_fewer_without_C_with_the_half_turn {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hS : HalfTurn w h) : False :=
  no_network_of_seven_marks_or_fewer_without_C_with_the_counts hn w h p q hA hB hQ
    (the_half_turn_gives_the_counts w h hS)

/-- 3. Nor the first and third held states alike, with C dropped. -/
theorem no_network_of_seven_marks_or_fewer_without_C_with_the_first_and_third_alike {n : ℕ} (hn : n ≤ 7)
    (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q)
    (hσ : ∃ σ : Equiv.Perm (Fin n),
      (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧ ∀ i, h 2 (σ i) = h 0 i) : False :=
  no_network_of_seven_marks_or_fewer_without_C_with_the_half_turn hn w h p q hA hB hQ
    ((halfTurn_iff_first_to_third w h hA).2 hσ)

/-- 4. E4 halves, is read by two marks in quarter turns and has the half turn. -/
theorem e4_meets_A_B_Q_and_S : ∃ h : Fin 4 → Fin 8 → Bool, ∃ p q : Fin 8,
    Halves e4Net h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ HalfTurn e4Net h := by
  obtain ⟨h, p, q, hA, hB, hQ, _, hS⟩ := e4_meets_all
  exact ⟨h, p, q, hA, hB, hQ, hS⟩

/-- 4. With C dropped, eight is the least: a network of eight marks meets A, B, Q and S, and none of fewer
does. -/
theorem eight_is_the_least_without_C :
    (∃ h : Fin 4 → Fin 8 → Bool, ∃ p q : Fin 8,
      Halves e4Net h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ HalfTurn e4Net h) ∧
    ∀ n, n < 8 → ∀ w : Net n, ¬ ∃ h : Fin 4 → Fin n → Bool, ∃ p q : Fin n,
      Halves w h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ HalfTurn w h := by
  refine ⟨e4_meets_A_B_Q_and_S, ?_⟩
  rintro n hn w ⟨h, p, q, hA, hB, hQ, hS⟩
  exact no_network_of_seven_marks_or_fewer_without_C_with_the_half_turn (by omega) w h p q hA hB hQ hS

end APFSib.EightMarks
