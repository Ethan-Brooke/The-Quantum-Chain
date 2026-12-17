/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_every_actual_knock_goes_to_the_next_stage_of_the_wiring_check
title: The wiring check follows the actual knock, including changes of several marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The first hitting time and simple trajectory from Sib row 1562, adapted to filtering lists of possible masks.
statement: The actual trajectory cannot be discarded as visited. Each step has a surviving branch, so if its check succeeds the real drawing reaches the next check or the final list.
-/
import Theorems.Thm_APFSeeker_filtering_by_the_next_state_never_drops_the_actual_wiring
import Theorems.Thm_APFSib_the_search_without_C_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_and_has_the_counts_however_many_marks_turn_in_a_step

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem walkKnock {n : ℕ} (w : Net n) (L : List ℕ) (hs : ℕ → ℕ) (c : ℕ)
    (r : ℕ → Fin n → Bool) (T F : ℕ)
    (atEnd : code (r T) = hs (c + 1))
    (before : ∀ t < T, code (r t) ≠ hs (c + 1))
    (distinct : ∀ s s', s < s' → s' ≤ T → r s ≠ r s')
    (update : ∀ t < T, r (t + 1) = step w (inputOf (c + 1)) (r t))
    (after : ∀ fuel, F ≤ fuel → ∀ Os,
      (List.ofFn fun i => maskOf (w i)) ∈ leafOk.choices' Os →
      (if c = 3 then (leafOk.choices' Os).all (allowed L)
        else walk L hs fuel (c+1) (hs (c+1)) [hs (c+1)] Os) = true →
      allowed L (List.ofFn fun i => maskOf (w i)) = true) :
    ∀ k t, T - t = k → t ≤ T → ∀ fuel, T - t + F < fuel → ∀ vis : List ℕ,
      (∀ v ∈ vis, ∃ s ≤ t, v = code (r s)) →
      ∀ Os, (List.ofFn fun i => maskOf (w i)) ∈ leafOk.choices' Os →
      walk L hs fuel c (code (r t)) vis Os = true →
      allowed L (List.ofFn fun i => maskOf (w i)) = true := by
  intro k
  induction k with
  | zero =>
    intro t hk ht fuel hfuel vis _ Os member passed
    have eq : t = T := by omega
    subst t
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel-1,by omega⟩
    rw [walk,if_pos atEnd] at passed
    exact after f (by omega) Os member passed
  | succ k ih =>
    intro t hk ht fuel hfuel vis earlier Os member passed
    have lt : t < T := by omega
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel-1,by omega⟩
    rw [walk,if_neg (before t lt),List.all_eq_true] at passed
    obtain ⟨Os',branch,member'⟩ := survives (Nat.bit (inputOf (c+1)) (code (r t))) Os _ member
    rw [nextCode,← update t lt] at branch
    have fresh : vis.contains (code (r (t+1))) = false := by
      rw [Bool.eq_false_iff]
      intro mem
      rw [List.contains_iff_mem] at mem
      obtain ⟨s,hs1,hv⟩ := earlier _ mem
      exact distinct s (t+1) (by omega) (by omega) (code_injective hv).symm
    have go := passed _ branch
    simp only [fresh,Bool.false_or] at go
    refine ih (t+1) (by omega) (by omega) f (by omega) _ ?_ _ member' go
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨t+1,le_refl _,rfl⟩
    · obtain ⟨s,hs1,e⟩ := earlier v hv
      exact ⟨s,by omega,e⟩

theorem stage {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h)
    (L : List ℕ) (hs : ℕ → ℕ) (g : ∀ c : Fin 4, hs c.val = code (h c))
    (g1 : ∀ c : Fin 4, hs (c.val + 1) = code (h (c + 1))) (c : Fin 4) (F : ℕ)
    (after : ∀ fuel, F ≤ fuel → ∀ Os,
      (List.ofFn fun i => maskOf (w i)) ∈ leafOk.choices' Os →
      (if c.val = 3 then (leafOk.choices' Os).all (allowed L)
        else walk L hs fuel (c.val+1) (hs (c.val+1)) [hs (c.val+1)] Os) = true →
      allowed L (List.ofFn fun i => maskOf (w i)) = true) :
    ∃ T, T + 1 ≤ 2 ^ n ∧ ∀ fuel, T + F < fuel → ∀ Os,
      (List.ofFn fun i => maskOf (w i)) ∈ leafOk.choices' Os →
      walk L hs fuel c.val (hs c.val) [hs c.val] Os = true →
      allowed L (List.ofFn fun i => maskOf (w i)) = true := by
  obtain ⟨T,hit,early,distinct,bound⟩ :=
    knock_run w (inputAt (c+1)) (h c) (h (c+1)) (hA.2.1 c)
  have hin : inputOf (c.val + 1) = inputAt (c+1) := by fin_cases c <;> rfl
  refine ⟨T,bound,?_⟩
  intro fuel hfuel Os mem passed
  have key := walkKnock w L hs c.val (run w (inputAt (c+1)) (h c)) T F
    (by rw [hit,g1])
    (fun t ht heq => early t ht (code_injective (heq.trans (g1 c))))
    distinct (fun t _ => by rw [hin,run_succ']) after
    (T-0) 0 rfl (Nat.zero_le _) fuel (by omega) [hs c.val]
    (by
      intro v hv
      rw [List.mem_singleton] at hv
      exact ⟨0,le_refl _,hv.trans (g c)⟩) Os mem
  have e : code (run w (inputAt (c+1)) (h c) 0) = hs c.val := (g c).symm
  rw [e] at key
  exact key passed

end Seeker.Force184
