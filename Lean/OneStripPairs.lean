/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Looks

/-!
**One strip, in pairs of moments.**
1. The movers that really exchange two strips, and no other. With them one strip alone has only its own steps, and every run of it that comes home adds up to nothing.
2. One run after another: the moments of the two together.
3. Which moment of the one run goes with which of the other: if the beginning of either closed run can be shifted by itself, every pair is there as often as every other. A shift of both together is not enough.
4. The order of two steps that have nothing to do with one another changes the amplitude, though the end is the same.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.When
open Simple (turn val Step)

/-- **the true exchanges:** one mover for each two different strips, and none that leaves all where it is -/
@[reducible] noncomputable def trueExchanges : Movers where
  many g := Fintype.card {p : Fin g × Fin g // p.1 < p.2}
  mv g c := let p := ((Fintype.equivFin _).symm c).1; Equiv.swap p.1 p.2
  all g := by
    refine top_le_iff.mp (Equiv.Perm.closure_isSwap.symm.le.trans (Subgroup.closure_mono ?_))
    rintro _ ⟨a, b, h, rfl⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨Fintype.equivFin _ ⟨(a, b), h⟩, by simp⟩
    · exact ⟨Fintype.equivFin _ ⟨(b, a), h⟩, by simp [Equiv.swap_comm]⟩

/-- none of them leaves all where it is -/
theorem none_is_idle (g : ℕ) (c : Fin (trueExchanges.many g)) : trueExchanges.mv g c ≠ 1 := by
  intro h
  have p := ((Fintype.equivFin {p : Fin g × Fin g // p.1 < p.2}).symm c).2
  have : Equiv.swap _ _ = (1 : Equiv.Perm (Fin g)) := h
  exact p.ne (Equiv.swap_eq_one_iff.1 this)

theorem moments_two {n : ℕ} [Movers] (w w' : Run n) (x : Reading n) : moments (w ++ w') x = moments w x ++ moments w' (run w x) := by
  have r : ∀ u, run (w ++ u) x = run u (run w x) := fun u => by simp [run, Simple.steps, List.foldl_append]
  have t : (w ++ w').inits.tail = w.inits.tail ++ (w'.inits.tail.map fun u => w ++ u) := by
    rw [List.inits_append, List.tail_append_of_ne_nil (fun h => by simpa [List.length_inits] using congrArg List.length h)]
  rw [moments, t, List.map_append, List.map_map]
  exact congrArg _ (List.map_congr_left fun u _ => r u)

/-- **2. One run after another: the amplitudes add, and so do the numbers of moments** -/
theorem they_add {n : ℕ} [Movers] (w w' : Run n) (x : Reading n) : num (moments (w ++ w') x) = num (moments w x) + num (moments w' (run w x)) ∧ (moments (w ++ w') x).length = (moments w x).length + (moments w' (run w x)).length := by
  rw [moments_two]; simp [num]

/-- **1. One strip alone, with true exchanges.** There is none to exchange it with, so its runs are its own steps. Every run that comes home adds up to nothing -/
theorem one_strip_that_comes_home : letI := trueExchanges; ∀ (w : Run 1) (x : Reading 1), run w x = x → num (moments w x) = 0 := by
  letI := trueExchanges
  intro w x h
  have none : ∀ c : Fin (Movers.many 1), False := fun c => by
    have p := ((Fintype.equivFin {p : Fin 1 × Fin 1 // p.1 < p.2}).symm c).2
    exact absurd p (by simp [Subsingleton.elim (Prod.fst _) (Prod.snd _)])
  have k : ∀ w : Run 1, (I - 1) * num (moments w x) 0 = I * (val (run w x 0) - val (x 0)) := fun w => by
    induction w using List.reverseRecOn with
    | nil => simp [moments, num, run, Simple.steps]
    | append_singleton w s ih =>
      rcases s with b | c
      · have e : run (w ++ [.inl b]) x 0 = turn (run w x 0) := by
          rw [Subsingleton.elim b 0]; simp [run, Simple.steps, Simple.step]
        have m : num (moments (w ++ [.inl b]) x) 0 = num (moments w x) 0 + val (run (w ++ [.inl b]) x 0) := by
          rw [(they_add w [.inl b] x).1, Pi.add_apply]; congr 1
          simp [moments, num, vec, run, Simple.steps, List.foldl_append]
        have v : val (turn (run w x 0)) = I * val (run w x 0) := by
          rcases run w x 0 with ⟨p, q⟩; cases p <;> cases q <;> simp [turn, val] <;> ring_nf <;> simp <;> ring
        rw [m, e, v, mul_add, ih]; ring
      · exact (none c).elim
  have z := k w; rw [h, sub_self, mul_zero] at z
  funext a; rw [Subsingleton.elim a 0]
  refine (mul_eq_zero.1 z).resolve_left fun q => ?_
  have := congrArg Complex.re q; norm_num at this

/-! ## 3. Which goes with which -/

/-- **every pair alike:** `m j k` is how often the moment `j` of the one closed run is there together with the moment `k` of the other. If each run can be begun anywhere, by itself, it is the same for all -/
theorem every_pair_alike {p q : ℕ} [NeZero p] [NeZero q] (m : ZMod p → ZMod q → ℕ) (h1 : ∀ j k, m (j + 1) k = m j k) (h2 : ∀ j k, m j (k + 1) = m j k) (j : ZMod p) (k : ZMod q) : m j k = m 0 0 := by
  have a : ∀ (i : ℕ) k, m i k = m 0 k := fun i k => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, h1, ih]
  have b : ∀ (i : ℕ), m 0 i = m 0 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, h2, ih]
  have := a j.val k; rw [ZMod.natCast_zmod_val] at this
  have t := b k.val; rw [ZMod.natCast_zmod_val] at t
  rw [this, t]

/-- a shift of both together is not enough -/
theorem both_together_is_not_enough : ∃ m : ZMod 2 → ZMod 2 → ℕ, (∀ j k, m (j + 1) (k + 1) = m j k) ∧ m 0 0 ≠ m 0 1 :=
  ⟨fun j k => if j = k then 1 else 0, by decide, by decide⟩

/-- two runs of two exchanges each, one after another or in turns: where the two stand after each step, home or exchanged. In turns every pair comes once. One after another one pair comes twice and one never -/
def stand (w : List Bool) : List (Bool × Bool) := w.inits.tail.map fun u => (u.count true % 2 = 1, u.count false % 2 = 1)
theorem in_turns_or_not : stand [true, false, true, false] = [(true, false), (true, true), (false, true), (false, false)] ∧ stand [true, true, false, false] = [(true, false), (false, false), (false, true), (false, false)] := by decide

/-! ## 4. The order of steps that have nothing to do with one another -/

theorem the_order_counts [Movers] : ∃ (w w' : Run 2) (x : Reading 2), (∀ y, run w y = y) ∧ (∀ y, run w' y = y) ∧ w.Perm w' ∧ num (moments w x) = ![4 + 2 * I, 2 + 4 * I] ∧ num (moments w' x) = ![2 + 2 * I, 4 * I] := by
  let A : Step 2 (Movers.many 2) := .inl 0
  let B : Step 2 (Movers.many 2) := .inl 1
  refine ⟨[A, A, A, B, A, B, B, B], [A, A, B, A, A, B, B, B], fun _ => (true, true), ?_, ?_, ?_, ?_, ?_⟩
  · intro y; funext a; fin_cases a
    · rcases h : y 0 with ⟨p, q⟩; simp [A, B, run, Simple.steps, Simple.step, turn, h]
    · rcases h : y 1 with ⟨p, q⟩; simp [A, B, run, Simple.steps, Simple.step, turn, h]
  · intro y; funext a; fin_cases a
    · rcases h : y 0 with ⟨p, q⟩; simp [A, B, run, Simple.steps, Simple.step, turn, h]
    · rcases h : y 1 with ⟨p, q⟩; simp [A, B, run, Simple.steps, Simple.step, turn, h]
  · exact ((List.Perm.swap B A _).cons A).cons A |>.trans (List.Perm.refl _)
  · funext a; fin_cases a <;> simp [A, B, moments, num, vec, run, Simple.steps, Simple.step, turn, val] <;> ring
  · funext a; fin_cases a <;> simp [A, B, moments, num, vec, run, Simple.steps, Simple.step, turn, val] <;> ring

end Minimal.Stages.When
#print axioms Minimal.Stages.When.none_is_idle
#print axioms Minimal.Stages.When.they_add
#print axioms Minimal.Stages.When.one_strip_that_comes_home
#print axioms Minimal.Stages.When.every_pair_alike
#print axioms Minimal.Stages.When.both_together_is_not_enough
#print axioms Minimal.Stages.When.in_turns_or_not
#print axioms Minimal.Stages.When.the_order_counts
