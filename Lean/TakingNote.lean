/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import UnlessAllCancels

/-!
**Taking note, from three plainer things.**
That taking note of where it is doesn't change how often it's found there follows from these: another that stands still beside it makes no difference, an exchange carries over what stands there, and it's never found where it has had no moment. To take note is one exchange.
-/
set_option autoImplicit false
open Complex

namespace Minimal.Noting

section Note
open Minimal.Stages.Own Minimal.Stages.Own.Two
open Simple (turn val)
variable {n : ℕ}

/-- **an exchange carries over what stands there:** exchange two places, and it's found at the one as often as it would have been at the other -/
def Carried {k : ℕ} (t : Runs k → Fin k → ℝ) : Prop := ∀ a b y, t (fun s => y (Equiv.swap a b s)) b = t y a
/-- **one that stands still beside it makes no difference** -/
def Still (s : Runs n → Fin n → ℝ) (t : Runs (n * 2) → Fin (n * 2) → ℝ) : Prop := ∀ x c, t (Two.beside 0 x) (two c 0) = s x c
/-- it's never found where it has had no moment -/
def NeverWhereNot {k : ℕ} (t : Runs k → Fin k → ℝ) : Prop := ∀ y s, y s = [] → t y s = 0

/-- to take note is one exchange -/
theorem note_is_an_exchange (c : Fin n) (x : Runs n) : noting c x = fun s => Two.beside (b := 2) 0 x (Equiv.swap (two c 0) (two c 1) s) := by
  funext s
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = two (a := n) (b := 2) i j := ⟨_, _, (two_of s).symm⟩
  have inj : ∀ (i i' : Fin n) (j j' : Fin 2), (two i j = two i' j') ↔ (i = i' ∧ j = j') := fun i i' j j' => by
    constructor
    · intro e; exact ⟨by simpa using congrArg (Two.firstOf (a := n) (b := 2)) e, by simpa using congrArg (Two.secondOf (a := n) (b := 2)) e⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases ic : i = c
  · subst ic
    fin_cases j
    · show noting i x (two i 0) = Two.beside 0 x (Equiv.swap (two i 0) (two i 1) (two i 0))
      rw [Equiv.swap_apply_left]; simp [noting, noteOf, Two.beside]
    · show noting i x (two i 1) = Two.beside 0 x (Equiv.swap (two i 0) (two i 1) (two i 1))
      rw [Equiv.swap_apply_right]; simp [noting, noteOf, Two.beside]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [inj, ic]) (by simp [inj, ic])]
    simp only [noting, noteOf, Two.beside, first_two, second_two, if_neg ic]

/-- **Taking note, from three plainer things** -/
theorem noted_from (s : Runs n → Fin n → ℝ) (t : Runs (n * 2) → Fin (n * 2) → ℝ) (still : Still s t) (carried : Carried t) (never : NeverWhereNot t) : Noted s t := by
  intro c x
  unfold atSecond
  rw [Finset.sum_eq_single c (fun i _ ic => never _ _ (by simp [noting, noteOf, ic])) (by simp), note_is_an_exchange, carried, still]

end Note
end Minimal.Noting
#print axioms Minimal.Noting.noted_from
