/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_a_half_turn_gives_the_same_arrival_times_two_knocks_apart
title: The same input direction has the same arrival times at opposite positions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Records 200 and 201, Sib rows 1530 and 1538.
statement: A fixed permutation of the wires transports every intermediate step two positions along the cycle. On a driven leg, being fixed at an update is equivalent to having reached the target.
-/
import Theorems.Thm_APFSib_the_half_turn_is_one_renaming_of_the_drawing_taking_the_first_held_state_to_the_third_the_two_moments_at_one_input_alike

set_option autoImplicit false

namespace Seeker.Time185
open APFSib.EightMarks

/-- At every intermediate update the same half-turn still relates the two traces. -/
theorem traceHalf {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (s : HalfTurn w h) :
    ∃ σ : Equiv.Perm (Fin n), relabelNet σ w = w ∧
      (∀ c, h (c+2) = h c ∘ σ.symm) ∧
      ∀ c t, run w (inputAt (c+2+1)) (h (c+2)) t = run w (inputAt (c+1)) (h c) t ∘ σ.symm := by
  obtain ⟨σ,hw,hs⟩ := s
  have re := relabel_self σ w hw
  have H (c : Fin 4) : h (c+2) = h c ∘ σ.symm := by
    funext i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hs c (σ.symm i)
  refine ⟨σ,re,H,?_⟩
  intro c t
  have flip : inputAt (c+2+1) = inputAt (c+1) := by fin_cases c <;> decide
  rw [flip,H c]
  simpa only [re] using run_relabel σ w (inputAt (c+1)) (h c) t

/-- The entire set of arrival times agrees, so its first element agrees too. -/
theorem opposite {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (s : HalfTurn w h)
    (c : Fin 4) (t : ℕ) :
    run w (inputAt (c+2+1)) (h (c+2)) t = h (c+2+1) ↔
    run w (inputAt (c+1)) (h c) t = h (c+1) := by
  obtain ⟨σ,_,H,go⟩ := traceHalf w h s
  rw [go c t,show c+2+1 = c+1+2 by fin_cases c <;> decide,H (c+1)]
  refine ⟨fun q => ?_,fun q => by rw [q]⟩
  funext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun q (σ i)

/-- For a driven orbit, no intermediate fixed state can be distinct from the next target. -/
theorem rests {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (a : Halves w h)
    (c : Fin 4) (t : ℕ) :
    step w (inputAt (c+1)) (run w (inputAt (c+1)) (h c) t) =
      run w (inputAt (c+1)) (h c) t ↔ run w (inputAt (c+1)) (h c) t = h (c+1) := by
  constructor
  · intro hs
    obtain ⟨u,hu⟩ := a.2.1 c
    have first := run_fixed w _ _ hs u
    have second := run_fixed w _ _ (a.1 (c+1)) t
    rw [run_add, Nat.add_comm, ← run_add, hu, second] at first
    exact first.symm
  · intro ht
    rw [ht]
    exact a.1 (c+1)

end Seeker.Time185
