/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_every_binary_eight_with_the_half_turn_is_E4_or_the_extra_state_drawing_if_the_check_passes
title: Every compatible eight is E4 or the extra-state drawing after the complete wiring check
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The counts and relabeling part of Sib row 1535 adapted here without assuming C. The transition argument uses all four knock runs.
statement: With crosses over at most two things and the half turn, the successful finite check forces one of just two drawings. In the second case it fixes the actual four driven states too.
-/
import Theorems.Thm_APFSeeker_all_four_actual_knocks_keep_the_original_candidate_wiring
import Theorems.Thm_APFSeeker_a_second_eight_satisfies_the_half_turn_and_has_an_extra_held_state

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem classify (done : check = true) (w : Net 8)
    (hcard : ∀ i, (w i).card ≤ 2) (h : Fin 4 → Fin 8 → Bool) (p q : Fin 8)
    (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) (hHT : HalfTurn w h) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∨
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = Extra184.other ∧
      ∀ c, h c ∘ τ.symm = Extra184.orbit c) := by
  have hS := the_half_turn_gives_the_counts w h hHT
  -- the four ways and their twins
  have pair : ∀ (x y : ℕ), rot2 x = y → rot2 y = x → ∀ i, (patOf h i = x ∨ patOf h i = y) →
      (∃ j, patOf h j = x) ∧ (∃ j, patOf h j = y) := by
    intro x y hxy hyx i hi
    obtain ⟨j, hj⟩ := twin_exists h hS i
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
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 8), Monotone (patOf h ∘ σ) :=
    ⟨_, Tuple.monotone_sort (patOf h)⟩
  have hA' := halves_relabel σ.symm w h hA
  have hHT' := halfTurn_relabel σ.symm w h hHT
  simp only [Equiv.symm_symm] at hA' hHT'
  have hcard' := relabel_card σ.symm w hcard
  have hsorted : (List.ofFn (patOf fun c => h c ∘ σ)).SortedLE := by
    rw [List.sortedLE_ofFn_iff]
    exact hσ
  have hperm : List.Perm (List.ofFn (patOf fun c => h c ∘ σ)) (List.ofFn (patOf h)) :=
    Equiv.Perm.ofFn_comp_perm σ (patOf h)
  have hmem : ∀ x, (∃ j, patOf h j = x) → x ∈ List.ofFn (patOf fun c => h c ∘ σ) := by
    intro x hx
    rw [hperm.mem_iff, List.mem_ofFn]
    exact hx
  have hHL := hasHalfTurn_of (relabelNet σ.symm w) (fun c => h c ∘ σ) hHT'
  obtain ⟨a3, a6, a9, a12⟩ := four
  obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn (patOf fun c => h c ∘ σ) := ⟨_, rfl⟩
  rw [← hLdef] at hsorted hperm hmem hHL
  have m3 := hmem 3 a3
  have m6 := hmem 6 a6
  have m9 := hmem 9 a9
  have m12 := hmem 12 a12
  have hL := eq_withTheFour L hsorted m3 m6 m9 m12
  have hLlen : L.length = 8 := by rw [hLdef, List.length_ofFn]
  have hrest : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists (8 - 4) 0 := by
    have hlen := length_rest L m3 m6 m9 m12
    rw [hLlen] at hlen
    rw [← hlen]
    apply mem_sortedLists
    · exact (List.sortedLE_iff_pairwise.1 hsorted).sublist (rest_sublist L)
    · intro x hx
      have hxL := (rest_sublist L).subset hx
      rw [hLdef, List.mem_ofFn] at hxL
      obtain ⟨j, rfl⟩ := hxL
      exact ⟨Nat.zero_le _, patOf_lt _ _⟩
  have hcounts : countsOk L = true := by
    unfold countsOk
    rw [List.all_eq_true]
    intro P hP
    rw [List.mem_range] at hP
    rw [beq_iff_eq, hperm.count_eq, hperm.count_eq, ← count_ofFn, ← count_ofFn]
    exact counts_of_sameCounts h hS P hP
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
  have rest4 : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists 4 0 := hrest
  have hbody := List.all_eq_true.mp done _ rest4
  unfold test at hbody
  dsimp only at hbody
  rw [← hL,hcounts,feasible_of_holds _ _ hgood] at hbody
  simp only [Bool.not_true,Bool.false_or] at hbody
  have hW : (List.ofFn fun i => maskOf (relabelNet σ.symm w i)) ∈
      leafOk.choices' ((List.range 8).map fun i =>
        crossMasks 8 i (heldPts (fun c => stateOf L (c % 4)))) := by
    apply mem_choices' _ _ (by simp)
    intro i h1 h2
    have hi : i < 8 := by simpa using h1
    rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    exact maskOf_mem_crossMasks (relabelNet σ.symm w) ⟨i,hi⟩ (hcard' _) _ hgood
  have ok := Seeker.Force184.four (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' L
    (fun c => stateOf L (c % 4)) g g1 _ hW hbody
  unfold allowed at ok
  rw [hHL,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ok
  rcases ok with hit | alt
  · obtain ⟨τ,ht⟩ := relabel_of_isE4 _ L hLlen hit
    exact Or.inl ⟨σ.symm.trans τ,by rw [← relabel_relabel]; exact ht⟩
  · rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at alt
    refine Or.inr ⟨σ.symm,?_,?_⟩
    · have masks : (List.ofFn fun i => maskOf (Extra184.other i)) = exception := by decide
      have e := alt.2.trans masks.symm
      funext i
      exact maskOf_injective (congrFun (List.ofFn_injective e) i)
    · intro c
      rw [Equiv.symm_symm]
      apply code_injective
      rw [← g c,alt.1]
      fin_cases c <;> decide

end Seeker.Force184
