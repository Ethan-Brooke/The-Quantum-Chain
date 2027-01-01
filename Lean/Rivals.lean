/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Common

/-!
**None of the four can be left out.** For each there is a rival that meets the other three.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading)
open Simple (turn)

/-! ### Without a common step: single marks, each turned over by itself, and exchanged. Real numbers only -/

/-- `n` marks. One can be turned over, and they can be exchanged -/
@[reducible] def bare (n : ℕ) : System (Fin n) where
  X := Fin n → Bool
  reads := id
  Step := Fin n ⊕ Equiv.Perm (Fin n)
  does := fun s x => match s with
    | .inl r => fun p => xor (x p) (decide (p = r))
    | .inr τ => fun p => x (τ p)

theorem bare_meets_three (n : ℕ) : NothingLost (bare n) ∧ AllReached (bare n) ∧ OneMeasure (bare n) := by
  have every : ∀ o, ∃ x, (bare n).reads x = o := fun o => ⟨o, rfl⟩
  refine ⟨fun s x y => ?_, ⟨⟨(fun _ => true : Fin n → Bool)⟩, fun x o => ?_⟩, fun A symm inv => ?_⟩
  · rcases s with r | τ
    · exact keeps_of (Equiv.refl _) (fun p => decide (p = r)) (fun _ => rfl) (fun _ => rfl)
    · exact keeps_of τ (fun _ => false) (fun i => (Bool.xor_false _).symm) (fun i => (Bool.xor_false _).symm)
  · -- turn over, one after another, those that are not as wanted
    have key : ∀ (L : List (Fin n)), L.Nodup → ∀ x : Fin n → Bool, ∀ p, (bare n).go (L.map .inl) x p = xor (x p) (decide (p ∈ L)) := fun L => by
      induction L with
      | nil => intro _ x p; show x p = xor (x p) (decide (p ∈ ([] : List (Fin n)))); simp
      | cons r L ih =>
        intro nd x p
        have nd' := List.nodup_cons.1 nd
        show (bare n).go (L.map .inl) (fun p => xor (x p) (decide (p = r))) p = _
        rw [ih nd'.2]
        by_cases e : p = r
        · subst e; simp [nd'.1]
        · simp [e]
    have : ∀ x : Fin n → Bool, ∃ w, (bare n).go w x = o := fun x => by
      refine ⟨((Finset.univ.filter fun p => x p ≠ o p).toList).map .inl, ?_⟩
      funext p
      rw [key _ (Finset.nodup_toList _) x p]
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x p <;> cases o p <;> simp
    exact this x
  · have off : ∀ p q, p ≠ q → A p q = 0 := fun p q ne => by
      have := entries every inv (w := [.inl p]) (Equiv.refl _) (fun i => decide (i = p)) (fun x i => rfl) p q
      simp [sg, Ne.symm ne] at this; linarith
    have eq : ∀ p q, A p p = A q q := fun p q => by
      have := entries every inv (w := [.inr (Equiv.swap p q)]) (Equiv.swap p q) (fun _ => false) (fun x i => (Bool.xor_false _).symm) p p
      simp [sg] at this; exact this.symm
    by_cases n0 : Nonempty (Fin n)
    · obtain ⟨z⟩ := n0
      exact ⟨A z z, fun p q => by by_cases e : p = q
                                  · subst e; simpa using eq p z
                                  · rw [off p q e, if_neg e]⟩
    · exact ⟨0, fun p => (n0 ⟨p⟩).elim⟩

/-- **with an odd number of marks there is no common step** -/
theorem bare_has_no_common_step (k : ℕ) : ¬ ∃ w, CommonStep (bare (2 * k + 1)) w := by
  rintro ⟨w, hw⟩
  obtain ⟨h1, h2, h3⟩ := bare_meets_three (2 * k + 1)
  have := even_marks h1 h2 h3 hw ⟨0⟩
  rw [Fintype.card_fin] at this
  exact (Nat.not_even_iff_odd.2 ⟨k, rfl⟩) this

/-! ### Two rings, three ways -/

/-- **without one measure:** two rings side by side, each with a turn of its own and nothing to exchange them -/
@[reducible] def sideBySide : System (Fin 2 × Bool) where
  X := Reading 2
  reads := marks
  Step := Fin 2
  does := fun r x a => if a = r then turn (x a) else x a

/-- **without everything reached**: two rings turned together, the first turned half round, and an exchange -/
@[reducible] def notAllReached : System (Fin 2 × Bool) where
  X := Reading 2
  reads := marks
  Step := Fin 3
  does := fun s x => match s with
    | 0 => fun a => turn (x a)
    | 1 => fun a => if a = 0 then turn (turn (x a)) else x a
    | 2 => fun a => x (a + 1)

/-- **without nothing lost:** two rings, each with a turn, an exchange, and a step that looks at both before it acts -/
@[reducible] def looksFirst : System (Fin 2 × Bool) where
  X := Reading 2
  reads := marks
  Step := Fin 4
  does := fun s x => match s with
    | 0 => fun a => if a = 0 then turn (x a) else x a
    | 1 => fun a => if a = 1 then turn (x a) else x a
    | 2 => fun a => x (a + 1)
    | 3 => fun a => if a = 0 ∧ x 0 = x 1 then turn (turn (x a)) else x a

theorem common_of_turn {C : System (Fin 2 × Bool)} {w : List C.Step} (g : GoesWithAll C w) (x₀ : C.X) (every : ∀ o, ∃ x, C.reads x = o)
    (h : ∀ x a, C.reads (C.go w x) (a, false) = !C.reads x (a, true) ∧ C.reads (C.go w x) (a, true) = C.reads x (a, false)) : CommonStep C w := by
  refine ⟨g, fun no => ?_, fun over => ?_⟩
  · have a := (h x₀ 0).1; have b := (h x₀ 0).2
    rw [no] at a b; rw [a] at b; revert b; cases C.reads x₀ (0, true) <;> simp
  · obtain ⟨x, hx⟩ := every fun _ => true
    have b := (h x 0).2; rw [over, hx] at b; simp at b

theorem swap2 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide

theorem side_by_side : NothingLost sideBySide ∧ AllReached sideBySide ∧ ¬ OneMeasure sideBySide ∧ ∃ w, CommonStep sideBySide w := by
  refine ⟨?_, ⟨⟨(fun _ => (true, true) : Reading 2)⟩, ?_⟩, ?_, ([0, 1] : List (Fin 2)), common_of_turn ?_ (fun _ => (true, true) : Reading 2) marks_all ?_⟩
  · show ∀ (s : Fin 2) (x y : Reading 2), same (marks (sideBySide.does s x)) (marks (sideBySide.does s y)) = same (marks x) (marks y)
    decide
  · intro x o
    obtain ⟨y, rfl⟩ := marks_all o
    have : ∀ x y : Reading 2, ∃ i j : Fin 4, marks (sideBySide.go (List.replicate i (0 : Fin 2) ++ List.replicate j (1 : Fin 2)) x) = marks y := by decide
    obtain ⟨i, j, h⟩ := this x y; exact ⟨_, h⟩
  · intro h
    obtain ⟨c, hc⟩ := h (fun p q => if p = q ∧ p.1 = 0 then 1 else 0) (fun p q => by by_cases e : p = q <;> simp [e, Ne.symm]) (by
      have t : ∀ o o' : Fin 2 × Bool → Bool, table (fun p q => if p = q ∧ p.1 = 0 then (1 : ℝ) else 0) o o' = sg (o (0, false)) * sg (o' (0, false)) + sg (o (0, true)) * sg (o' (0, true)) := fun o o' => by
        simp [table, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have n : ∀ b, sg (!b) = - sg b := fun b => by cases b <;> simp [sg]
      intro s x y
      rw [t, t]
      have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
      rcases hs s with rfl | rfl
      · simp only [sideBySide, marks, turn, if_true, Bool.false_eq_true, if_false, n]; ring
      · simp [sideBySide, marks])
    have a := hc (0, false) (0, false); have b := hc (1, false) (1, false)
    simp at a b; rw [← b] at a; norm_num at a
  · show ∀ (s : Fin 2) (x : Reading 2), marks (sideBySide.go ([0, 1] : List (Fin 2)) (sideBySide.does s x)) = marks (sideBySide.does s (sideBySide.go ([0, 1] : List (Fin 2)) x))
    decide
  · show ∀ (x : Reading 2) (a : Fin 2), marks (sideBySide.go ([0, 1] : List (Fin 2)) x) (a, false) = !marks x (a, true) ∧ marks (sideBySide.go ([0, 1] : List (Fin 2)) x) (a, true) = marks x (a, false)
    decide

theorem not_all_reached : NothingLost notAllReached ∧ ¬ AllReached notAllReached ∧ OneMeasure notAllReached ∧ ∃ w, CommonStep notAllReached w := by
  refine ⟨?_, ?_, one_measure_of marks_all ⟨([0] : List (Fin 3)), ?_⟩ ?_ ?_, ([0] : List (Fin 3)), common_of_turn ?_ (fun _ => (true, true) : Reading 2) marks_all ?_⟩
  · show ∀ (s : Fin 3) (x y : Reading 2), same (marks (notAllReached.does s x)) (marks (notAllReached.does s y)) = same (marks x) (marks y)
    decide
  · rintro ⟨-, h⟩
    -- how many of the four marks are on stays even
    let ev : Reading 2 → Bool := fun x => xor (xor (x 0).1 (x 0).2) (xor (x 1).1 (x 1).2)
    have one : ∀ (s : Fin 3) (x : Reading 2), ev (notAllReached.does s x) = ev x := by decide
    have all : ∀ (w : List (Fin 3)) (x : Reading 2), ev (notAllReached.go w x) = ev x := fun w => by
      induction w with
      | nil => intro x; rfl
      | cons s w ih => intro x; exact (ih _).trans (one s x)
    obtain ⟨w, hw⟩ := h (fun _ => (true, true) : Reading 2) (marks fun a => (true, decide (a = 0)))
    have inj : ∀ x y : Reading 2, marks x = marks y → ev x = ev y := by decide
    have := inj _ _ hw
    rw [all w] at this; exact absurd this (by decide)
  · show ∀ (x : Reading 2) (a : Fin 2), marks (notAllReached.go ([0] : List (Fin 3)) x) (a, false) = !marks x (a, true) ∧ marks (notAllReached.go ([0] : List (Fin 3)) x) (a, true) = marks x (a, false)
    decide
  · have : ∀ r : Fin 2, (∀ (x : Reading 2) (a : Fin 2) (b : Bool), marks (notAllReached.go (if r = 0 then ([1] : List (Fin 3)) else [2, 1, 2]) x) (a, b) = xor (marks x (a, b)) (decide (a = r))) := by decide
    exact fun r => ⟨_, this r⟩
  · have : ∀ r r' : Fin 2, (∀ (x : Reading 2) (a : Fin 2) (b : Bool), marks (notAllReached.go (if r = r' then ([] : List (Fin 3)) else [2]) x) (a, b) = marks x (Equiv.swap r r' a, b)) := by decide
    exact fun r r' => ⟨_, Equiv.swap r r', Equiv.swap_apply_left _ _, this r r'⟩
  · show ∀ (s : Fin 3) (x : Reading 2), marks (notAllReached.go ([0] : List (Fin 3)) (notAllReached.does s x)) = marks (notAllReached.does s (notAllReached.go ([0] : List (Fin 3)) x))
    decide
  · show ∀ (x : Reading 2) (a : Fin 2), marks (notAllReached.go ([0] : List (Fin 3)) x) (a, false) = !marks x (a, true) ∧ marks (notAllReached.go ([0] : List (Fin 3)) x) (a, true) = marks x (a, false)
    decide

theorem looks_first : ¬ NothingLost looksFirst ∧ AllReached looksFirst ∧ OneMeasure looksFirst ∧ ∃ w, CommonStep looksFirst w := by
  refine ⟨?_, ⟨⟨(fun _ => (true, true) : Reading 2)⟩, ?_⟩, one_measure_of marks_all ⟨([0, 1] : List (Fin 4)), ?_⟩ ?_ ?_, ([0, 1] : List (Fin 4)), common_of_turn ?_ (fun _ => (true, true) : Reading 2) marks_all ?_⟩
  · intro h
    have := h (3 : Fin 4) (fun _ => (true, true) : Reading 2) (fun a => if a = 0 then (true, true) else (false, true) : Reading 2)
    exact absurd this (by decide)
  · intro x o
    obtain ⟨y, rfl⟩ := marks_all o
    have : ∀ x y : Reading 2, ∃ i j : Fin 4, marks (looksFirst.go (List.replicate i (0 : Fin 4) ++ List.replicate j (1 : Fin 4)) x) = marks y := by decide
    obtain ⟨i, j, h⟩ := this x y; exact ⟨_, h⟩
  · show ∀ (x : Reading 2) (a : Fin 2), marks (looksFirst.go ([0, 1] : List (Fin 4)) x) (a, false) = !marks x (a, true) ∧ marks (looksFirst.go ([0, 1] : List (Fin 4)) x) (a, true) = marks x (a, false)
    decide
  · have : ∀ r : Fin 2, (∀ (x : Reading 2) (a : Fin 2) (b : Bool), marks (looksFirst.go (if r = 0 then ([0, 0] : List (Fin 4)) else [1, 1]) x) (a, b) = xor (marks x (a, b)) (decide (a = r))) := by decide
    exact fun r => ⟨_, this r⟩
  · have : ∀ r r' : Fin 2, (∀ (x : Reading 2) (a : Fin 2) (b : Bool), marks (looksFirst.go (if r = r' then ([] : List (Fin 4)) else [2]) x) (a, b) = marks x (Equiv.swap r r' a, b)) := by decide
    exact fun r r' => ⟨_, Equiv.swap r r', Equiv.swap_apply_left _ _, this r r'⟩
  · show ∀ (s : Fin 4) (x : Reading 2), marks (looksFirst.go ([0, 1] : List (Fin 4)) (looksFirst.does s x)) = marks (looksFirst.does s (looksFirst.go ([0, 1] : List (Fin 4)) x))
    decide
  · show ∀ (x : Reading 2) (a : Fin 2), marks (looksFirst.go ([0, 1] : List (Fin 4)) x) (a, false) = !marks x (a, true) ∧ marks (looksFirst.go ([0, 1] : List (Fin 4)) x) (a, true) = marks x (a, false)
    decide

/-- **None of the four can be left out.** For each, some system meets the other three and not that one -/
theorem none_can_be_left_out :
    (¬ NothingLost looksFirst ∧ AllReached looksFirst ∧ OneMeasure looksFirst ∧ ∃ w, CommonStep looksFirst w) ∧
    (NothingLost notAllReached ∧ ¬ AllReached notAllReached ∧ OneMeasure notAllReached ∧ ∃ w, CommonStep notAllReached w) ∧
    (NothingLost sideBySide ∧ AllReached sideBySide ∧ ¬ OneMeasure sideBySide ∧ ∃ w, CommonStep sideBySide w) ∧
    ∀ k, NothingLost (bare (2 * k + 1)) ∧ AllReached (bare (2 * k + 1)) ∧ OneMeasure (bare (2 * k + 1)) ∧ ¬ ∃ w, CommonStep (bare (2 * k + 1)) w :=
  ⟨looks_first, not_all_reached, side_by_side, fun k => ⟨(bare_meets_three _).1, (bare_meets_three _).2.1, (bare_meets_three _).2.2, bare_has_no_common_step k⟩⟩

end Forcing
#print axioms Forcing.none_can_be_left_out
