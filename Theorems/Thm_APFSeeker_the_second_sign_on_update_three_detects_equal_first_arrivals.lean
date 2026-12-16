/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_the_second_sign_on_update_three_detects_equal_first_arrivals
title: A single reading of the second sign detects equal first arrival times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 184 binary classification and the sign order of record 205. The phase convention begins with the second sign low on the unmarked input.
statement: In the binary eight with half-turn, seeing the second sign still low at three is equivalent to the E4 wiring up to a renaming with first arrivals all at four.
-/
import Theorems.Thm_APFSeeker_one_gate_changing_on_the_fourth_rising_update_identifies_E4_and_all_first_arrivals

set_option autoImplicit false

namespace Seeker.Time185
open APFSib.EightMarks

open Seeker.Force184

/-- For the output whose held signs start low, high, high, a genuine E4 ring
    is still low after three updates. Neither phase zero nor port 7 is hardcoded. -/
theorem low (x : Fin 8 → Bool) (fixed : step e4Net false x = x) (i : Fin 8)
    (start : x i = false) (one : run e4Net true x 4 i = true)
    (two : run e4Net false (run e4Net true x 4) 4 i = true) :
    run e4Net true x 3 i = false := by
  obtain ⟨d,hd,he⟩ := e4_has_exactly_four_held_states _ _ fixed
  change x = Wide184.held d at he
  subst x
  revert start one two
  have check : ∀ (c : Fin 4) (j : Fin 8), false = inputAt c →
      Wide184.held c j = false → run e4Net true (Wide184.held c) 4 j = true →
      run e4Net false (run e4Net true (Wide184.held c) 4) 4 j = true →
      run e4Net true (Wide184.held c) 3 j = false := by decide +kernel
  exact check d i hd

/-- The single ordered output reading at three is an exact test, in either naming of the gates. -/
theorem gateIff (w : Net 8) (hc : binary w) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves w h) (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (s : HalfTurn w h) (h0 : h 0 q = false) (h1 : h 1 q = true) (h2 : h 2 q = true) :
    run w true (h 0) 3 q = false ↔
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∧
      ∀ c t, run w (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  rcases rates w hc h p q a b r s with ⟨⟨τ,e⟩,all⟩ | ⟨_,early⟩
  · have start := (halves_relabel τ w h a).1 0
    rw [e] at start
    have one : run w true (h 0) 4 = h 1 := (all 0 4).mpr le_rfl
    have two : run w false (h 1) 4 = h 2 := (all 1 4).mpr le_rfl
    have swap (z : Fin 8 → Bool) (v : Bool) (t : ℕ) :
        run e4Net v (z ∘ τ.symm) t = run w v z t ∘ τ.symm := by rw [← e, run_relabel]
    have atThree := low (h 0 ∘ τ.symm) start (τ q)
      (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h0)
      (by rw [swap,one]; simp only [Function.comp_apply,Equiv.symm_apply_apply,h1])
      (by rw [swap,one,swap,two]; simp only [Function.comp_apply,Equiv.symm_apply_apply,h2])
    rw [swap] at atThree
    exact iff_of_true (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using atThree)
      ⟨⟨τ,e⟩,all⟩
  · have three : run w true (h 0) 3 = h 1 := (early 0 3).mpr (by decide)
    rw [three,h1]
    refine iff_of_false (by decide) ?_
    rintro ⟨_,all⟩
    exact (by decide : ¬ (4 : ℕ) ≤ 3) ((all 0 3).mp three)

end Seeker.Time185
