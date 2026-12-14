/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_without_C_every_mark_having_its_twin_two_knocks_on_is_still_enough_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_and_has_the_twins
title: Without C, every mark having its twin two knocks on is still enough: no network of seven marks or fewer
 halves, is read by two marks in quarter turns and has every mark's twin, however many marks turn in a step
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 21:33 Pacific, "Proceed" (a direction; not a ruling), on Sib's offer to type,
 without C, that the twins alone force eight. Used: this packet's first, third, sixth and seventh definition
 files, and its theorem files on the twins, on the search without C and on eight without C.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. C (one mark turns at a time) is dropped throughout.
 1. searchNextTwins_finds: if a network halves (A), is read by two marks (B) in quarter turns (Q) and every mark
    has its twin two knocks on, the search without C with the ways closed two knocks on is true. The proof is the
    search without C's, with the twins in place of the counts.
 2. searchNextTwins_eq_false_of_le_seven: for seven marks or fewer it is false. The kernel runs it: for six or
    fewer at once, for seven in the same three parts as the search with the counts.
 3. no_network_of_seven_marks_or_fewer_without_C_with_twins: so no network of seven marks or fewer, crosses over
    any sets, meets A, B, Q and the twins.
 4. eight_is_the_least_with_twins_without_C: E4 meets A, B, Q and the twins with eight marks; nothing of fewer
    does.
note: The twins are the weakest of the three conditions on file: S gives the counts and the counts give the twins
 (the_half_turn_gives_twins, the_counts_give_twins). So this holds the C-free results of the tenth theorem file
 as cases. What C still does: with C and S, crosses over at most two things, E4 is the only eight; without C
 that is not shown, nor is it with the twins alone (seven such eights with C, by search). No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_with_C_dropped_eight_is_still_the_least_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_and_has_the_half_turn
import Theorems.Thm_APFSib_every_mark_having_its_twin_two_knocks_on_is_enough_no_network_of_seven_marks_or_fewer_meets_A_B_Q_C_and_the_twins_weaker_than_the_half_turn
import Definitions.Def_APFSib_TheSearchWithoutCWithTheWaysClosedTwoKnocksOn

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. The search without C with the twins finds every network that halves, is read by two marks in quarter turns
and has every mark's twin two knocks on. -/
theorem searchNextTwins_finds {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (hT : EveryMarkHasItsTwinTwoKnocksOn h) : searchNextTwins n = true := by
  -- the four ways and their twins
  have pair : ∀ (x y : ℕ), rot2 x = y → rot2 y = x → ∀ i, (patOf h i = x ∨ patOf h i = y) →
      (∃ j, patOf h j = x) ∧ (∃ j, patOf h j = y) := by
    intro x y hxy hyx i hi
    obtain ⟨j, hj'⟩ := hT i
    have hj := patOf_of_twin h i j hj'
    rcases hi with hi | hi
    · rw [hi, hxy] at hj
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rw [hi, hyx] at hj
      exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  have four : (∃ j, patOf h j = 3) ∧ (∃ j, patOf h j = 6) ∧ (∃ j, patOf h j = 9) ∧
      (∃ j, patOf h j = 12) := by
    rcases gray_ways h p q hB hQ with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl p hp
      obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
    · obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl p hp
      obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
  -- sort the marks by the ways they read
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (patOf h ∘ σ) :=
    ⟨_, Tuple.monotone_sort (patOf h)⟩
  have hA' := halves_relabel σ.symm w h hA
  simp only [Equiv.symm_symm] at hA'
  have hsorted : (List.ofFn (patOf fun c => h c ∘ σ)).SortedLE := by
    rw [List.sortedLE_ofFn_iff]
    exact hσ
  have hperm : List.Perm (List.ofFn (patOf fun c => h c ∘ σ)) (List.ofFn (patOf h)) :=
    Equiv.Perm.ofFn_comp_perm σ (patOf h)
  have hmem : ∀ x, (∃ j, patOf h j = x) → x ∈ List.ofFn (patOf fun c => h c ∘ σ) := by
    intro x hx
    rw [hperm.mem_iff, List.mem_ofFn]
    exact hx
  obtain ⟨a3, a6, a9, a12⟩ := four
  obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn (patOf fun c => h c ∘ σ) := ⟨_, rfl⟩
  rw [← hLdef] at hsorted hperm hmem
  have m3 := hmem 3 a3
  have m6 := hmem 6 a6
  have m9 := hmem 9 a9
  have m12 := hmem 12 a12
  have hL := eq_withTheFour L hsorted m3 m6 m9 m12
  have hrest : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists (n - 4) 0 := by
    have hlen := length_rest L m3 m6 m9 m12
    have hLlen : L.length = n := by rw [hLdef, List.length_ofFn]
    rw [hLlen] at hlen
    rw [← hlen]
    apply mem_sortedLists
    · exact (List.sortedLE_iff_pairwise.1 hsorted).sublist (rest_sublist L)
    · intro x hx
      have hxL := (rest_sublist L).subset hx
      rw [hLdef, List.mem_ofFn] at hxL
      obtain ⟨j, rfl⟩ := hxL
      exact ⟨Nat.zero_le _, patOf_lt _ _⟩
  have htwins : twinsOk L = true := by
    unfold twinsOk
    rw [List.all_eq_true]
    intro P hP
    rw [List.contains_iff_mem]
    rw [hperm.mem_iff, List.mem_ofFn] at hP
    obtain ⟨i, rfl⟩ := hP
    obtain ⟨j, hj⟩ := hT i
    rw [hperm.mem_iff, List.mem_ofFn]
    exact ⟨j, patOf_of_twin h i j hj⟩
  -- held states as numbers
  have g : ∀ c : Fin 4, stateOf L (c.val % 4) = code (h c ∘ σ) := by
    intro c
    rw [Nat.mod_eq_of_lt c.2, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) c
  have g1 : ∀ c : Fin 4, stateOf L ((c.val + 1) % 4) = code (h (c + 1) ∘ σ) := by
    intro c
    have e : (c.val + 1) % 4 = (c + 1).val := by fin_cases c <;> rfl
    rw [e, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) (c + 1)
  have hheld : ∀ c : Fin 4, (stateOf L (c.val % 4), inputAt c, stateOf L (c.val % 4)) =
      encodeNext (h c ∘ σ) (inputAt c) (step (relabelNet σ.symm w) (inputAt c) (h c ∘ σ)) := by
    intro c
    have := hA'.1 c
    simp only at this
    rw [this, g c]
    rfl
  have hgood : ∀ pt ∈ heldPtsNext (fun c => stateOf L (c % 4)),
      ∃ z a, pt = encodeNext z a (step (relabelNet σ.symm w) a z) := by
    intro pt hpt
    simp only [heldPtsNext, List.mem_cons, List.mem_nil_iff, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl
    · exact ⟨_, _, hheld 0⟩
    · exact ⟨_, _, hheld 1⟩
    · exact ⟨_, _, hheld 2⟩
    · exact ⟨_, _, hheld 3⟩
  -- the four knocks
  obtain ⟨T3, b3, K3⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 3 0 (fun _ _ _ _ => rfl)
  obtain ⟨T2, b2, K2⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 2 (T3 + 1) (fun fuel hf pts hp => K3 fuel (by omega) pts hp)
  obtain ⟨T1, b1, K1⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 1 (T2 + T3 + 2)
    (fun fuel hf pts hp => K2 fuel (by omega) pts hp)
  obtain ⟨T0, b0, K0⟩ := knockNext_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA'
    (fun c => stateOf L (c % 4)) g g1 0 (T1 + T2 + T3 + 3)
    (fun fuel hf pts hp => K1 fuel (by omega) pts hp)
  unfold searchNextTwins searchFromTwins
  rw [List.any_eq_true]
  refine ⟨_, hrest, ?_⟩
  rw [← hL, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨htwins, feasibleNext_of_made _ _ hgood, K0 (4 * 2 ^ n + 4) (by omega) _ hgood⟩

/-- 2. Running the search over two lists in turn is running it over both. -/
theorem searchFromTwins_append (n : ℕ) (l1 l2 : List (List ℕ)) :
    searchFromTwins n (l1 ++ l2) = (searchFromTwins n l1 || searchFromTwins n l2) := by
  unfold searchFromTwins
  rw [List.any_append]

/-- 2. For six marks or fewer it finds nothing (run by the kernel). -/
theorem searchNextTwins_eq_false_of_le_six : ∀ n, n ≤ 6 → searchNextTwins n = false := by
  intro n hn
  interval_cases n
  all_goals decide +kernel

/-- 2. Seven marks, first part: the other three ways begin 0, 0 (run by the kernel). -/
theorem searchFromTwins_seven_part_one :
    searchFromTwins 7 (((sortedLists 1 0).map (0 :: ·)).map (0 :: ·)) = false := by
  decide +kernel

/-- 2. Seven marks, second part: they begin 0 and then more than 0 (run by the kernel). -/
theorem searchFromTwins_seven_part_two :
    searchFromTwins 7 (((List.range' 1 15).flatMap fun Q => (sortedLists 1 Q).map (Q :: ·)).map (0 :: ·)) =
      false := by
  decide +kernel

/-- 2. Seven marks, third part: they begin with more than 0 (run by the kernel). -/
theorem searchFromTwins_seven_part_three :
    searchFromTwins 7 ((List.range' 1 15).flatMap fun P => (sortedLists 2 P).map (P :: ·)) = false := by
  decide +kernel

/-- 2. For seven marks it finds nothing. -/
theorem searchNextTwins_seven : searchNextTwins 7 = false := by
  unfold searchNextTwins
  rw [show 7 - 4 = 3 from rfl, sortedLists_three_in_three_parts, searchFromTwins_append, searchFromTwins_append,
    searchFromTwins_seven_part_one, searchFromTwins_seven_part_two, searchFromTwins_seven_part_three]
  rfl

/-- 2. For seven marks or fewer it finds nothing. -/
theorem searchNextTwins_eq_false_of_le_seven : ∀ n, n ≤ 7 → searchNextTwins n = false := by
  intro n hn
  rcases Nat.lt_or_ge n 7 with h | h
  · exact searchNextTwins_eq_false_of_le_six n (by omega)
  · rw [show n = 7 by omega]
    exact searchNextTwins_seven

/-- 3. No network of seven marks or fewer meets A, B, Q and the twins, with C dropped. -/
theorem no_network_of_seven_marks_or_fewer_without_C_with_twins {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hT : EveryMarkHasItsTwinTwoKnocksOn h) : False := by
  have h1 := searchNextTwins_finds w h p q hA hB hQ hT
  rw [searchNextTwins_eq_false_of_le_seven n hn] at h1
  exact Bool.false_ne_true h1

/-- 4. With C dropped, eight is the least with the twins: E4 meets A, B, Q and the twins, and nothing of fewer
marks does. -/
theorem eight_is_the_least_with_twins_without_C :
    (∃ h : Fin 4 → Fin 8 → Bool, ∃ p q : Fin 8,
      Halves e4Net h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ EveryMarkHasItsTwinTwoKnocksOn h) ∧
    ∀ n, n < 8 → ∀ (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n), Halves w h →
      ReadByTwo h p q → QuarterTurns h p q → EveryMarkHasItsTwinTwoKnocksOn h → False := by
  refine ⟨?_, fun n hn w h p q hA hB hQ hT =>
    no_network_of_seven_marks_or_fewer_without_C_with_twins (by omega) w h p q hA hB hQ hT⟩
  obtain ⟨h, p, q, hA, hB, hQ, hS⟩ := e4_meets_A_B_Q_and_S
  exact ⟨h, p, q, hA, hB, hQ, the_half_turn_gives_twins e4Net h hS⟩

end APFSib.EightMarks
