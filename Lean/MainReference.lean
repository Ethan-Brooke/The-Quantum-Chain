/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MainForm

/-!
**The reference need never be touched.**

In the paper a system may exchange any of its strips, the reference among them. Here: if there is a swap for each two strips, every process on the others can be done with the reference left alone.
-/

set_option autoImplicit false

namespace MainPaper

open Minimal
open Simple (Bits step steps)

variable {n : ℕ}

/-- **the reference left alone:** any process on the `n` strips that are read can be done by steps and swaps none of which moves strip `0` -/
theorem the_reference_alone (u : List (Simple.Step n (n * n))) : ∃ w : List (Simple.Step (n + 1) ((n + 1) * (n + 1))), (∀ s ∈ w, ¬ Moves (everyExchange (n + 1)) s 0) ∧
    ∀ x : Bits (n + 1), steps (everyExchange (n + 1)) w x 0 = x 0 ∧
      (fun a : Fin n => told (steps (everyExchange (n + 1)) w x 0) (steps (everyExchange (n + 1)) w x a.succ)) = steps (everyExchange n) u fun a => told (x 0) (x a.succ) := by
  induction u with
  | nil => exact ⟨[], by simp, fun x => ⟨rfl, rfl⟩⟩
  | cons s u ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨t, ht, one⟩ : ∃ t : Simple.Step (n + 1) ((n + 1) * (n + 1)), ¬ Moves (everyExchange (n + 1)) t 0 ∧ ∀ x : Bits (n + 1), (fun a : Fin n => told (step (everyExchange (n + 1)) t x 0) (step (everyExchange (n + 1)) t x a.succ)) = step (everyExchange n) s fun a => told (x 0) (x a.succ) := by
      cases s with
      | inl r =>
        have nm : ¬ Moves (everyExchange (n + 1)) (.inl r.succ) 0 := fun q => absurd (show (0 : Fin (n + 1)) = r.succ from q) (Fin.succ_ne_zero r).symm
        refine ⟨.inl r.succ, nm, fun x => funext fun a => ?_⟩
        rw [step_apply (everyExchange (n + 1)) _ x 0 nm]
        by_cases e : a = r
        · subst e; simp [step, told_turn]
        · simp [step, e]
      | inr j =>
        have hs := every_exchange_has n
        have f0 : everyExchange (n + 1) (finProdFinEquiv ((finProdFinEquiv.symm j).1.succ, (finProdFinEquiv.symm j).2.succ)) 0 = 0 := hs.2 j
        have nm : ¬ Moves (everyExchange (n + 1)) (.inr (finProdFinEquiv ((finProdFinEquiv.symm j).1.succ, (finProdFinEquiv.symm j).2.succ))) 0 := fun q => q f0
        refine ⟨_, nm, fun x => funext fun a => ?_⟩
        rw [step_apply (everyExchange (n + 1)) _ x 0 nm]
        show told (x 0) (x (everyExchange (n + 1) _ a.succ)) = told (x 0) (x (everyExchange n j a).succ)
        rw [hs.1 j a]
    refine ⟨t :: w, fun s' m => (List.mem_cons.1 m).elim (fun e => e ▸ ht) (hw s'), fun x => ?_⟩
    have o := h (step (everyExchange (n + 1)) t x)
    refine ⟨(show steps _ (t :: w) x 0 = steps _ w (step _ t x) 0 from rfl).trans (o.1.trans (step_apply _ _ _ _ ht)), ?_⟩
    show (fun a : Fin n => told (steps _ w (step _ t x) 0) (steps _ w (step _ t x) a.succ)) = steps _ u (step _ s _)
    rw [o.2, one]

/-- **and moving it isn't harmless:** exchange the reference with one of two strips, on both of two systems. They agreed in two outputs of the four, and now agree in none -/
theorem moving_the_reference : ∃ x y : Bits 3, Stages.alike (fun a : Fin 2 => told (x 0) (x a.succ)) (fun a : Fin 2 => told (y 0) (y a.succ)) = 2 ∧
    Stages.alike (fun a : Fin 2 => told (x (Equiv.swap 0 1 0)) (x (Equiv.swap 0 1 a.succ))) (fun a : Fin 2 => told (y (Equiv.swap 0 1 0)) (y (Equiv.swap 0 1 a.succ))) = 0 :=
  ⟨fun _ => (false, false), ![(false, false), (true, true), (false, false)], by decide, by decide⟩

end MainPaper
#print axioms MainPaper.the_reference_alone
#print axioms MainPaper.moving_the_reference
