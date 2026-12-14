/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_every_mark_having_its_twin_two_knocks_on_is_enough_no_network_of_seven_marks_or_fewer_meets_A_B_Q_C_and_the_twins_weaker_than_the_half_turn
title: Every mark having its twin two knocks on is enough: no network of seven marks or fewer halves, is read by two
 marks in quarter turns, turns one mark at a time and has every mark's twin; this is weaker than the half turn
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:04 Pacific, "keep pushing" (a direction; not a ruling). Used: this packet's
 three definition files and its two other theorem files.
status: PROVED (standard axioms or fewer; the search is run by the kernel, decide +kernel, not native code).
 No definitions.
statement: in words.
 1. patOf_of_twin: a twin reads the way two knocks on.
 2. searchTwins_finds: if a network halves (A), is read by two marks (B) in quarter turns (Q), turns one mark at
    a time (C) and every mark has its twin two knocks on, the search with the ways closed two knocks on is true.
 3. searchTwins_eq_false_of_le_seven: for n at most 7 it is false.
 4. no_network_of_seven_marks_or_fewer_with_twins: so no network of at most seven marks, crosses over any sets,
    meets A, B, Q, C and the twins.
 5. the_half_turn_gives_twins, the_counts_give_twins: S gives the twins, and so do the counts two knocks on. So
    the twins are the least of the three, and they are what eight needs.
 6. eight_is_the_least_with_twins: E4 meets A, B, Q, C and the twins with eight marks; nothing of fewer does.
note: The twins say nothing of the wiring and nothing of counts: only that whatever one mark reads, some mark reads
 two knocks on. With the reading marks' crosses alone (each reading mark has a mark that reads its opposite),
 seven marks suffice, by this seat's search (C, not typed): E4 less the mark marked only at the fourth held
 state. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn_so_E4s_eight_are_the_least
import Definitions.Def_APFSib_EveryMarkHasItsTwinTwoKnocksOnAndTheSearchWithTheWaysClosedTwoKnocksOn
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. A twin reads the way two knocks on. -/
theorem patOf_of_twin {n : ℕ} (h : Fin 4 → Fin n → Bool) (i j : Fin n)
    (hj : ∀ c, h c j = h (c + 2) i) : patOf h j = rot2 (patOf h i) := by
  have e0 : h 0 j = h 2 i := hj 0
  have e1 : h 1 j = h 3 i := hj 1
  have e2 : h 2 j = h 0 i := hj 2
  have e3 : h 3 j = h 1 i := hj 3
  unfold patOf
  rw [e0, e1, e2, e3]
  generalize h 0 i = x0
  generalize h 1 i = x1
  generalize h 2 i = x2
  generalize h 3 i = x3
  revert x0 x1 x2 x3
  decide

/-- 2. The search with the ways closed two knocks on finds every network with the twins. -/
theorem searchTwins_finds {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) (hC : OneAtATime w h)
    (hT : EveryMarkHasItsTwinTwoKnocksOn h) : searchTwins n = true := by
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
  have hC' := oneAtATime_relabel σ.symm w h hC
  simp only [Equiv.symm_symm] at hA' hC'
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
  have hgood : ∀ pt ∈ heldPts (fun c => stateOf L (c % 4)),
      ∃ z a e, PointHolds (relabelNet σ.symm w) z a e ∧ pt = encodePt z a e := by
    intro pt hpt
    have hheld : ∀ c : Fin 4, PointHolds (relabelNet σ.symm w) (h c ∘ σ) (inputAt c) none := by
      intro c i
      have := congrFun (hA'.1 c) i
      simpa [step] using this
    simp only [heldPts, List.mem_cons, List.mem_nil_iff, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, hheld 0, by rw [encodePt, ← g 0]; rfl⟩
    · exact ⟨_, _, _, hheld 1, by rw [encodePt, ← g 1]; rfl⟩
    · exact ⟨_, _, _, hheld 2, by rw [encodePt, ← g 2]; rfl⟩
    · exact ⟨_, _, _, hheld 3, by rw [encodePt, ← g 3]; rfl⟩
  -- the four knocks
  obtain ⟨T3, b3, K3⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 3 0 (fun _ _ _ _ => rfl)
  obtain ⟨T2, b2, K2⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 2 (T3 + 1) (fun fuel hf pts hp => K3 fuel (by omega) pts hp)
  obtain ⟨T1, b1, K1⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 1 (T2 + T3 + 2)
    (fun fuel hf pts hp => K2 fuel (by omega) pts hp)
  obtain ⟨T0, b0, K0⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 0 (T1 + T2 + T3 + 3)
    (fun fuel hf pts hp => K1 fuel (by omega) pts hp)
  unfold searchTwins
  rw [List.any_eq_true]
  refine ⟨_, hrest, ?_⟩
  rw [← hL, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨htwins, feasible_of_holds _ _ hgood, K0 (4 * 2 ^ n + 4) (by omega) _ hgood⟩

/-- 3. For seven marks or fewer it finds nothing (run by the kernel). -/
theorem searchTwins_eq_false_of_le_seven : ∀ n, n ≤ 7 → searchTwins n = false := by
  intro n hn
  interval_cases n
  all_goals decide +kernel

/-- 4. No network of seven marks or fewer meets A, B, Q, C and the twins. -/
theorem no_network_of_seven_marks_or_fewer_with_twins {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hC : OneAtATime w h) (hT : EveryMarkHasItsTwinTwoKnocksOn h) :
    False := by
  have h1 := searchTwins_finds w h p q hA hB hQ hC hT
  rw [searchTwins_eq_false_of_le_seven n hn] at h1
  exact Bool.false_ne_true h1

/-- 5. The half turn gives the twins. -/
theorem the_half_turn_gives_twins {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hS : HalfTurn w h) : EveryMarkHasItsTwinTwoKnocksOn h := by
  obtain ⟨σ, _, hσ⟩ := hS
  intro i
  refine ⟨σ i, fun c => ?_⟩
  have h1 := hσ (c + 2) i
  have e : c + 2 + 2 = c := by fin_cases c <;> rfl
  rw [e] at h1
  exact h1

/-- 5. The counts two knocks on give the twins. -/
theorem the_counts_give_twins {n : ℕ} (h : Fin 4 → Fin n → Bool) (hS : SameCountsTwoKnocksOn h) :
    EveryMarkHasItsTwinTwoKnocksOn h := by
  intro i
  have hc := hS fun c => h (c + 2) i
  have hpos : 0 < (Finset.univ.filter fun j => (fun c => h (c + 2) j) = fun c => h (c + 2) i).card :=
    Finset.card_pos.2 ⟨i, by simp⟩
  rw [← hc] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, fun c => congrFun hj c⟩

/-- 6. Eight is the least with the twins: E4 meets A, B, Q, C and the twins, and nothing of fewer marks does. -/
theorem eight_is_the_least_with_twins :
    (∃ w : Net 8, ∃ h : Fin 4 → Fin 8 → Bool, ∃ p q : Fin 8, Halves w h ∧ ReadByTwo h p q ∧
        QuarterTurns h p q ∧ OneAtATime w h ∧ EveryMarkHasItsTwinTwoKnocksOn h) ∧
      ∀ n, n < 8 → ∀ (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n), Halves w h →
        ReadByTwo h p q → QuarterTurns h p q → OneAtATime w h →
        EveryMarkHasItsTwinTwoKnocksOn h → False := by
  refine ⟨?_, fun n hn w h p q hA hB hQ hC hT =>
    no_network_of_seven_marks_or_fewer_with_twins (by omega) w h p q hA hB hQ hC hT⟩
  obtain ⟨h, p, q, hA, hB, hQ, hC, hS⟩ := e4_meets_all
  exact ⟨e4Net, h, p, q, hA, hB, hQ, hC, the_half_turn_gives_twins e4Net h hS⟩

end APFSib.EightMarks
