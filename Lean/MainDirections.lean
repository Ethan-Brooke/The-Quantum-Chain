/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalWayRound
import OneGrid

/-!
# Spatial directions: the statements in the form in which the paper has them

Each theorem gathers, under one name, what the paper states of the direction in which a system moves. The proofs are in `MinimalGoes`, `MinimalWayRound` and `GridOfAnswers`. The numbers in the names are internal. The table of correspondence in the Technical Supplement gives the numbers of the printed theorems.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace MainPaper

open Minimal Minimal.Goes

/-- **Its rings decide.** (a) Some places, any at all, with `r` rings at each, and a change that loses nothing. How much of a thing that stood at `x` comes to `y` is what a question of the thing's own rings is paid. There is one question for each place, each positive, and they add up to 1. (b) Now a step the same at every place of a real space, by finitely many ways. With one ring to a place, all goes one way.
(c) So if two ways are taken there are two rings to a place or more. (d) And two are enough -/
theorem theorem34 :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ) (W : Matrix (X × Fin r) (X × Fin r) ℂ), Wᴴ * W = 1 → ∀ x, ∃ Q : X → Matrix (Fin r) (Fin r) ℂ, (∀ y, (Q y).PosSemidef) ∧ ∑ y, Q y = 1 ∧
      ∀ y a, ((∑ i, normSq (∑ j, W (y, i) (x, j) * a j) : ℝ) : ℂ) = star a ⬝ᵥ (Q y *ᵥ a)) ∧
    ∀ (V : Type) [AddCommGroup V] [DecidableEq V] [Module ℝ V] (S : Finset V),
      (∀ A : V → Matrix (Fin 1) (Fin 1) ℂ, Alike S A → ∃ h, ∀ h', h' ≠ h → A h' = 0) ∧
      (∀ (r : ℕ) (A : V → Matrix (Fin r) (Fin r) ℂ), Alike S A → ∀ h h', h ≠ h' → A h ≠ 0 → A h' ≠ 0 → 2 ≤ r) ∧
      ((∃ v : V, v ≠ 0) → ∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ ∃ h h', h ≠ h' ∧ A h ≠ 0 ∧ A h' ≠ 0) :=
  ⟨fun _ _ _ _ W undo x => ⟨fun y => (part W x y)ᴴ * part W x y, its_rings_decide W undo x⟩,
    fun _ _ _ _ _ => ⟨fun _ k => one_ring_is_carried k, fun _ _ k _ _ ne a a' => this_way_or_that_takes_two k ne a a', fun ⟨_, v0⟩ => two_are_enough v0⟩⟩

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Module ℝ V]

/-- **How it goes.** Two rings to a place, and a step the same at every place. (a) How it goes along `p`, `D p`, is a Hermitian matrix. (b) It is what a long wave feels: a wave that gains `ε p` from place to place is turned, beside the flat one, by `D p` for each `ε`, as `ε` goes to nought.
(c) Let the step ask one yes-or-no question `P`, go the way `v` on yes and the way back on no, and then change the rings by `U`. Then `D p` is `p v` times 1 for yes and -1 for no. (d) The arrow of `D p` is linear in `p`, and is nought just where all goes alike along `p` -/
theorem theorem35 (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) (k : Alike S A) :
    (∀ p : V →ₗ[ℝ] ℝ, (going S A p)ᴴ = going S A p) ∧
    (∀ (p : V →ₗ[ℝ] ℝ) (i j : Fin 2), HasDerivAt (fun ε : ℝ => ((flat S A)ᴴ * onWave S A (ε • p)) i j) (-(I * going S A p i j)) 0) ∧
    (∀ (B : V → Matrix (Fin 2) (Fin 2) ℂ) (v : V) (U P : Matrix (Fin 2) (Fin 2) ℂ), v ≠ -v → Uᴴ * U = 1 → B v = U * P → B (-v) = U * (1 - P) → ∀ p : V →ₗ[ℝ] ℝ, going {v, -v} B p = ((p v : ℝ) : ℂ) • (P - (1 - P))) ∧
    ∃ T : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (Fin 3 → ℝ), (∀ p, T p = Three.three (going S A p)) ∧ ∀ p, T p = 0 ↔ ∃ c : ℝ, going S A p = (c : ℂ) • 1 :=
  ⟨going_adj k, a_long_wave, fun _ _ _ _ v0 u a b p => going_there_and_back v0 u a b p, arrow S A, fun _ => rfl, arrow_nought k⟩

/-- **Three.** `V` has some finite number of dimensions. (a) There is a step in which the rings have a say in every direction exactly when `V` has three dimensions or fewer. (b) If every question of the rings is told by some direction, `V` has three dimensions or more. (c) There is a step in which both are so exactly when `V` has three dimensions -/
theorem theorem36 [FiniteDimensional ℝ V] :
    ((∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ ∀ p, p ≠ 0 → ¬ NoSay S A p) ↔ Module.finrank ℝ V ≤ 3) ∧
    (∀ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), EveryQuestion S A → 3 ≤ Module.finrank ℝ V) ∧
    ((∃ (S : Finset V) (A : V → Matrix (Fin 2) (Fin 2) ℂ), Alike S A ∧ (∀ p, p ≠ 0 → ¬ NoSay S A p) ∧ EveryQuestion S A) ↔ Module.finrank ℝ V = 3) :=
  ⟨a_say_in_every_direction_iff, fun _ _ e => not_lt.1 fun few => with_fewer_a_question_is_left few e, three_from_both_sides⟩

/-- **The grid of the answers.** Hops along `d` axes, each with a question that points along an arrow `w a` in three numbers. A place is the answers added up. (a) Suppose that up to any distance there are finitely many tallies, and that every arrow is some sum of the `w a`. Then there are three axes. Two runs of hops end at one place just when they have the same tally, every tally is had, and no two places are nearer than some distance.
(b) With three axes the first condition brings the second. (c) Let each hop leave its marks on a page with one ring for each axis and one beside. All that merged runs can tell of them is the tally -/
theorem theorem37 {d : ℕ} (w : Fin d → Fin 3 → ℝ) :
    (Finitely w → (∀ r : Fin 3 → ℝ, ∃ p : Fin d → ℝ, ∑ a, p a • w a = r) → d = 3 ∧ (∀ r r' : Minimal.Run d, place w r = place w r' ↔ tally r = tally r') ∧ (∀ t : Fin d → ℤ, ∃ r : Minimal.Run d, tally r = t) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ r r' : Minimal.Run d, tally r ≠ tally r' → c ≤ (place w r - place w r') ⬝ᵥ (place w r - place w r')) ∧
    (d = 3 → Finitely w → ∀ r : Fin 3 → ℝ, ∃ p : Fin d → ℝ, ∑ a, p a • w a = r) ∧
    ∀ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin (d + 1))), Simple.Joined σ → ∀ r r' : Minimal.Run d,
      (∀ S : List (List (Simple.Step (d + 1) m)), Simple.self (Simple.done σ S (marks r)) = Simple.self (Simple.done σ S (marks r'))) ↔ tally r = tally r' :=
  ⟨fun f n => the_grid w f ((no_rest_iff w).2 n), fun e f => (no_rest_iff w).1 ((the_grid_iff w).2 ⟨e, f⟩).2, fun _ _ h r r' => what_a_page_can_tell h r r'⟩

end MainPaper

#print axioms MainPaper.theorem34
#print axioms MainPaper.theorem35
#print axioms MainPaper.theorem36
#print axioms MainPaper.theorem37
