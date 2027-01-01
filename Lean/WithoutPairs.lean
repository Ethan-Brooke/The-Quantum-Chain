/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Asked
import OnPairs

/-!
# What is left of a question without the rule of pairs

The moments and the questions are those of `Asked`. The rule of pairs is Sorkin's: moments contribute to an answer singly and two at a time.

* Without the rule, any two runs can be told apart for certain, if one isn't the other turned as a whole (`without_pairs`). All the other conditions hold. For three strips that stand in one of sixteen ways, a question names the right one each time (`sixteen_for_certain`). Quantum theory allows 3 in 16.
* It takes two counters for each strip (`counter_p`, `counter_q`): one up for a 1 and one down for a 0. They don't tell the order, and they don't tell how many moments there were.
* With the rule, what an answer comes to isn't a number of meetings (`not_a_number_of_meetings`).
* The second condition of `Asked` can be made smaller (`smaller`): of a run in which everything cancels, no answer comes.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- a question of which all is asked but the rule of pairs -/
structure Loose (n : ℕ) (O : Type) [Fintype O] where
  often : O → List (Place n) → ℝ
  order : ∀ o (F G : List (Place n)), F.Perm G → often o F = often o G
  cancel : ∀ o (F : List (Place n)) (s : Fin n) (x : Bool × Bool), often o (F ++ [(s, x), (s, turn (turn x))]) = often o F
  relational : ∀ o (F : List (Place n)), often o (allOn F) = often o F
  nothing : ∀ o, often o [] = 0
  least : ∀ o F, 0 ≤ often o F
  stepped : ∀ (s : Fin n) (F : List (Place n)), ∑ o, often o (oneOn s F) = ∑ o, often o F
  exchanged : ∀ (s t : Fin n) (F : List (Place n)), ∑ o, often o (swapped s t F) = ∑ o, often o F

/-- the one is the other, turned as a whole -/
def Alike (u v : Fin n → ℂ) : Prop := ∃ k : ℕ, u = I ^ k • v

theorem alike_turned (u v : Fin n → ℂ) : Alike (I • u) v ↔ Alike u v := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k + 3, ?_⟩
    have : (I ^ 3 : ℂ) • (I • u) = u := by rw [smul_smul, ← pow_succ, I_pow_four, one_smul]
    rw [← this, h, smul_smul, ← pow_add, add_comm]
  · rintro ⟨k, h⟩; exact ⟨k + 1, by rw [h, smul_smul, pow_succ']⟩

theorem alike_back {u v : Fin n → ℂ} (h : Alike u v) : Alike v u := by
  obtain ⟨k, h⟩ := h
  refine ⟨3 * k, ?_⟩
  rw [h, smul_smul, ← pow_add, show 3 * k + k = 4 * k by ring, pow_mul, I_pow_four, one_pow, one_smul]

theorem alike_two {u v w : Fin n → ℂ} (h : Alike u v) (k : Alike v w) : Alike u w := by
  obtain ⟨i, h⟩ := h; obtain ⟨j, k⟩ := k; exact ⟨i + j, by rw [h, k, smul_smul, pow_add]⟩

open Classical in
/-- **Without the rule of pairs any two runs can be told apart for certain,** if one isn't the other turned as a whole. However many the runs are, there is one question that names each of them rightly every time -/
theorem without_pairs {D : Type} [Fintype D] (run : D → List (Place n)) (there : ∀ d, comes (run d) ≠ 0) (apart : ∀ d e, Alike (comes (run d)) (comes (run e)) → d = e) :
    ∃ q : Loose n (Option D), ∀ d, q.often (some d) (run d) = 1 ∧ ∀ o, o ≠ some d → q.often o (run d) = 0 := by
  let f : Option D → List (Place n) → ℝ := fun o F => match o with
    | some d => if Alike (comes F) (comes (run d)) then 1 else 0
    | none => if comes F = 0 ∨ ∃ d, Alike (comes F) (comes (run d)) then 0 else 1
  have by_number : ∀ o F G, comes F = comes G → f o F = f o G := fun o F G h => by cases o <;> simp only [f, h]
  have only : ∀ F d e, Alike (comes F) (comes (run d)) → Alike (comes F) (comes (run e)) → d = e := fun F d e h k => apart d e (alike_two (alike_back h) k)
  have all : ∀ F, ∑ o, f o F = if comes F = 0 then 0 else 1 := fun F => by
    rw [Fintype.sum_option]
    by_cases z : comes F = 0
    · have no : ∀ d, ¬ Alike (comes F) (comes (run d)) := fun d h => there d (by obtain ⟨k, e⟩ := alike_back h; rw [e, z, smul_zero])
      simp [f, z]; intro d; rw [← z]; exact no d
    · by_cases w : ∃ d, Alike (comes F) (comes (run d))
      · obtain ⟨d, h⟩ := w
        have s : ∑ e, f (some e) F = 1 := by
          rw [Finset.sum_eq_single d (fun e _ ne => if_neg fun k => ne (only F e d k h)) (by simp)]; exact if_pos h
        have t : f none F = 0 := if_pos (.inr ⟨d, h⟩)
        rw [s, t, if_neg z, zero_add]
      · have s : ∑ e, f (some e) F = 0 := Finset.sum_eq_zero fun e _ => if_neg fun k => w ⟨e, k⟩
        have t : f none F = 1 := if_neg fun h => h.elim z w
        rw [s, t, if_neg z, add_zero]
  refine ⟨⟨f, fun o F G h => by_number o F G (comes_perm h), fun o F s x => by_number o _ _ (comes_cancels F s x), fun o F => ?_, fun o => ?_, fun o F => ?_, fun s F => ?_, fun s t F => ?_⟩, fun d => ⟨if_pos ⟨0, by simp⟩, fun o h => ?_⟩⟩
  · cases o <;> simp only [f, Count.comes_turned, alike_turned, smul_eq_zero, I_ne_zero, false_or]
  · cases o with
    | none => exact if_pos (.inl rfl)
    | some d => exact if_neg fun h => there d (by obtain ⟨k, e⟩ := alike_back h; rw [e, comes_nil, smul_zero])
  · cases o <;> simp only [f] <;> split_ifs <;> norm_num
  · rw [all, all]; congr 1; refine propext ⟨fun h => funext fun t => ?_, fun h => funext fun t => ?_⟩
    · have := congrFun h t; rw [comes_oneOn] at this; split_ifs at this
      · simpa using this
      · exact this
    · rw [comes_oneOn, h]; simp
  · rw [all, all]; congr 1; refine propext ⟨fun h => funext fun r => ?_, fun h => funext fun r => ?_⟩
    · have := congrFun h (Equiv.swap s t r); rw [comes_swapped, Equiv.swap_apply_self] at this; exact this
    · rw [comes_swapped, h]; rfl
  · cases o with
    | none => exact if_pos (.inr ⟨d, 0, by simp⟩)
    | some e => exact if_neg fun k => h (congrArg some (apart d e k).symm)

/-- three strips, one moment each: the second and the third so many steps on from the first -/
def ways (g : Fin 4 × Fin 4) : List (Place 3) := [(0, (true, true)), (1, turn^[g.1.val] (true, true)), (2, turn^[g.2.val] (true, true))]

/-- **sixteen ways to stand, named rightly every time** -/
theorem sixteen_for_certain : ∃ q : Loose 3 (Option (Fin 4 × Fin 4)), ∀ g, q.often (some g) (ways g) = 1 ∧ ∀ o, o ≠ some g → q.often o (ways g) = 0 := by
  have at0 : ∀ g, comes (ways g) 0 = val (true, true) := fun g => by simp [comes, ways]
  have at1 : ∀ g, comes (ways g) 1 = val (turn^[g.1.val] (true, true)) := fun g => by simp [comes, ways]
  have at2 : ∀ g, comes (ways g) 2 = val (turn^[g.2.val] (true, true)) := fun g => by simp [comes, ways]
  have v : val (true, true) ≠ 0 := by simp [val, Complex.ext_iff]
  have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
    rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
  have dec : ∀ i j : Fin 4, turn^[i.val] (true, true) = turn^[j.val] (true, true) → i = j := by decide
  refine without_pairs ways (fun g h => v (by rw [← at0 g, h]; rfl)) fun g h ⟨k, e⟩ => ?_
  have u : (I ^ k : ℂ) = 1 := by
    have := congrFun e 0; rw [Pi.smul_apply, at0, at0, smul_eq_mul] at this
    exact mul_right_cancel₀ v (by rw [one_mul]; exact this.symm)
  rw [u, one_smul] at e
  exact Prod.ext (dec _ _ (one _ _ (by rw [← at1, ← at1, e]))) (dec _ _ (one _ _ (by rw [← at2, ← at2, e])))

/-- one counter at a strip: up for a 1 of its first bit and down for a 0. After the run it shows the one part of the strip's number -/
theorem counter_p (a : Fin n) (F : List (Place n)) : (F.map fun m => if m.1 = a then (if m.2.1 then (1 : ℝ) else -1) else 0).sum = (comes F a).re := by
  induction F with
  | nil => simp [comes]
  | cons m F ih =>
    rw [List.map_cons, List.sum_cons, ih, comes_cons, Pi.add_apply, add_re]; congr 1
    rcases m with ⟨b, p, q⟩; by_cases h : b = a
    · subst h; cases p <;> cases q <;> simp [val]
    · simp [h, Ne.symm h]
/-- and one more for its second bit, which shows the other part -/
theorem counter_q (a : Fin n) (F : List (Place n)) : (F.map fun m => if m.1 = a then (if m.2.2 then (1 : ℝ) else -1) else 0).sum = (comes F a).im := by
  induction F with
  | nil => simp [comes]
  | cons m F ih =>
    rw [List.map_cons, List.sum_cons, ih, comes_cons, Pi.add_apply, add_im]; congr 1
    rcases m with ⟨b, p, q⟩; by_cases h : b = a
    · subst h; cases p <;> cases q <;> simp [val]
    · simp [h, Ne.symm h]

theorem Count.in_twos (a : Count n) : Pairs.InTwos a.often := ⟨a.order, a.pairs, a.nothing⟩

/-- **What an answer comes to is no number of meetings.** If no two moments took away from an answer, it would never come at all -/
theorem not_a_number_of_meetings (a : Count n) (h : ∀ m k, 0 ≤ a.pair m k) (F : List (Place n)) : a.often F = 0 := by
  have z : ∀ m k, a.pair m k = 0 := fun m ⟨t, y⟩ => by
    have p := h m (t, turn (turn y)); rw [a.pair_opposite] at p; exact le_antisymm (by linarith) (h m (t, y))
  have w : ∀ m, a.often [m] = 0 := fun ⟨s, x⟩ => by rw [a.alone, z]; simp
  rw [Pairs.pairs_are a.in_twos]
  induction F with
  | nil => rfl
  | cons m F ih =>
    have e : (F.map fun k => Pairs.both a.often [m] [k]) = F.map fun _ => (0 : ℝ) := List.map_congr_left fun k _ => z m k
    rw [Pairs.told, ih, w, e]; simp

/-- **The second condition can be made smaller.** Ask only that no answer comes of two moments that cancel, nor of two such twos together. With the rule of pairs, and as no answer comes less often than never, all of it follows -/
theorem smaller {f : List (Place n) → ℝ} (h : Pairs.InTwos f) (relational : ∀ F, f (allOn F) = f F) (least : ∀ F, 0 ≤ f F)
    (one : ∀ s x, f [(s, x), (s, turn (turn x))] = 0) (two : ∀ s x t y, f [(s, x), (s, turn (turn x)), (t, y), (t, turn (turn y))] = 0) : ∃ a : Answer n, a.often = f :=
  ⟨⟨⟨f, h.order, h.pairs, fun F s x => Pairs.cancelled_is_gone h least (fun m => (m.1, turn (turn m.2))) (fun k => one k.1 k.2) (fun m k => two m.1 m.2 k.1 k.2) F (s, x), relational, h.nothing⟩, least⟩, rfl⟩

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.without_pairs
#print axioms Minimal.Stages.Own.sixteen_for_certain
#print axioms Minimal.Stages.Own.counter_p
#print axioms Minimal.Stages.Own.counter_q
#print axioms Minimal.Stages.Own.not_a_number_of_meetings
#print axioms Minimal.Stages.Own.smaller
