/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Fair
import WhatIsUndone

/-!
**What a fair apparatus gives of the conditions on shares.**
Ask a fair apparatus where the occupant is. The part of its ways to stand that settle each place is the square there, out of all the squares (`fair_finds_by_the_squares`). So these parts keep every condition that the second route puts on shares: the order, a mirror passed there and back, found at just one place and never where it has had no moment, what is done among the other places, and both sentences on two (`the_rest_are_results`).
That is said of the parts, which are counts. That something comes as often as its part is another matter (`EvenReturns`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Rest

section Rest
open Minimal.Stages.Own Minimal.Stages.Own.Two
open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)
variable {n : ℕ} {m : ℕ → ℕ} {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

theorem one_strip (s : Fin n) (l : List (Bool × Bool)) : ∃ H : List (Bits n), ∀ r, zs H r = if r = s then 2 * comesTo l else 0 := by
  induction l with
  | nil => exact ⟨[], fun r => by simp [zs, comesTo]⟩
  | cons p l ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨Function.update (fun _ => (true, true)) s p :: Function.update (fun _ => (false, false)) s p :: H, fun r => ?_⟩
    have zx : ∀ y : Bits n, z y r = val (y r) := fun _ => rfl
    rw [Simple.zs_cons, Simple.zs_cons, Pi.add_apply, Pi.add_apply, hH, zx, zx]
    by_cases rs : r = s
    · subst rs; simp [comesTo]; ring
    · simp [rs, val]; ring

/-- moments that each strip has for itself can be had as lists of configurations of all the strips, twice over -/
theorem as_configurations (x : Runs n) : ∃ H : List (Bits n), ∀ r, zs H r = 2 * comesTo (x r) := by
  classical
  suffices ∀ S : Finset (Fin n), ∃ H : List (Bits n), ∀ r, zs H r = if r ∈ S then 2 * comesTo (x r) else 0 by
    obtain ⟨H, h⟩ := this Finset.univ; exact ⟨H, fun r => by simpa using h r⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun r => by simp [zs]⟩
  | insert s S sS ih =>
    obtain ⟨H, hH⟩ := ih
    obtain ⟨G, hG⟩ := one_strip s (x s)
    refine ⟨G ++ H, fun r => ?_⟩
    rw [Simple.zs_append, Pi.add_apply, hG, hH]
    by_cases rs : r = s
    · subst rs; simp [sS]
    · simp [rs]

/-- **Ask a fair apparatus where it is.** There is an experiment that starts from the run, twice over, and asks at which strip. The part of the ways to stand that settle each strip is the square there, out of all the squares -/
theorem fair_finds_by_the_squares (w : Fair σ) (hσ : ∀ n, Joined (σ n)) (x : Runs n) (x0 : NotAll x) :
    ∃ (T : Trial n) (a : Asked σ T) (e : T.ι ≃ Fin n), (∀ i r, zs (T.left i) r = if r = e i then 4 * comesTo (x r) else 0) ∧ ∀ i, part (w.out a) i = shares x (e i) := by
  classical
  obtain ⟨H, hH⟩ := as_configurations x
  have live : self H ≠ 0 := fun h => by
    obtain ⟨s, hs⟩ := x0
    have q := self_sum H
    rw [h] at q
    have z0 : ∑ r, normSq (zs H r) = 0 := by push_cast at q; linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => normSq_nonneg (zs H r)).mp z0 s (Finset.mem_univ _)
    rw [normSq_eq_zero, hH] at this
    exact hs (by simpa using this)
  let T := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Fin n) (fun _ => id) fun _ => [[]]
  let e : T.ι ≃ Fin n := ⟨fun i => i.2, fun k => ⟨(), k⟩, fun ⟨(), k⟩ => rfl, fun k => rfl⟩
  have num : ∀ (i : T.ι) r, zs (T.left i) r = if r = e i then 4 * comesTo (x r) else 0 := fun i r => by
    obtain ⟨u, k⟩ := i
    refine (Minimal.World.inWhich_left (σ := σ) H id u k r).trans ?_
    show (if r = k then _ else _) = if r = k then _ else _
    split_ifs with h
    · rw [hH]; ring
    · rfl
  have sz : ∀ i : T.ι, (self (T.left i) : ℝ) = 8 * normSq (comesTo (x (e i))) := fun i => by
    rw [self_sum, Finset.sum_eq_single (e i) (fun r _ h => by rw [num, if_neg h, map_zero]) (by simp), num, if_pos rfl, map_mul]
    norm_num [normSq_apply]; ring
  refine ⟨T, Minimal.World.inWhich (σ := σ) H live id, e, num, fun i => ?_⟩
  rw [w.its_share hσ, shareOf, sz]
  simp only [sz, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num), shares, e.sum_comp fun s => normSq (comesTo (x s))]

/-- **The rest are results.** The parts that a fair apparatus gives to the places keep every condition that the article puts on shares: no trace of the order, of a round, of a mirror passed there and back, or of what is done among the other places, never found where it has had no moment, found at just one, what is done to one of two leaves no trace at the other, and taking note doesn't change how often -/
theorem the_rest_are_results (w : Fair σ) (hσ : ∀ n, Joined (σ n)) :
    ∃ q : ∀ n, Runs n → Fin n → ℝ, (∀ n (x : Runs n), NotAll x → ∃ (T : Trial n) (a : Asked σ T) (e : T.ι ≃ Fin n), (∀ i r, zs (T.left i) r = if r = e i then 4 * comesTo (x r) else 0) ∧ ∀ i, part (w.out a) i = q n x (e i)) ∧
      (∀ n, NoTrace (q n)) ∧ (∀ n (d e : Fin n), Two.Back.ThereAndBack (q n) d e) ∧ ∀ n, Two.Apart (a := n) (b := 2) (q (n * 2)) ∧ Two.Noted (q n) (q (n * 2)) :=
  ⟨fun _ => shares, fun _ x x0 => fair_finds_by_the_squares w hσ x x0, fun _ => the_squares_keep_them, fun _ => Two.Back.the_squares_pass, fun _ => the_squares_have_both⟩

end Rest
end Minimal.Rest
#print axioms Minimal.Rest.fair_finds_by_the_squares
#print axioms Minimal.Rest.the_rest_are_results
