/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsNeeded

/-!
**Three conditions instead of four.** `Room` says that a strip without moments, inserted anywhere, makes no difference to how often the system is found at the others. It implies the second and the fourth condition of `FromTheSums.lean` (`vacant`, `pad`). Born's rule for the strip at which a system is found is therefore equivalent to three conditions (`born_iff_three`), and none of them can be omitted (`none_can_be_left_out`).
-/

set_option autoImplicit false
open Filter Topology
namespace Minimal.Stages.Own.Two.Traces.Needed
open Minimal.Stages.Own.Two.Often
open Minimal.Stages.Own.Two.Order (among among_left among_at among_not)
variable {n : ℕ} {W : Often.World}

/-- the strips of the image are found as often as before -/
def Keeps (W : Often.World) {n m : ℕ} (e : Fin n ↪ Fin m) : Prop :=
  ∀ (x : Runs n) (hx : NotAll x) (c : Fin n), AsOften (Often.part (W.found (among e x) (among_left e hx)) (e c)) (Often.part (W.found x hx) c)

/-- **A strip without moments makes no difference to how often the system is found at the others,** wherever it is inserted. -/
def Room (W : Often.World) : Prop := ∀ {n : ℕ} (i : Fin (n + 1)), Keeps W i.succAboveEmb

theorem found_same {x y : Runs n} (h : x = y) (hx : NotAll x) (hy : NotAll y) (c : Fin n) :
    Often.part (W.found x hx) c = Often.part (W.found y hy) c := by subst h; rfl

theorem all_in_all {ι : Type} [Fintype ι] (f : ℕ → ι) (M : ℕ) : ∑ i, Often.part f i M = Often.far (fun _ => True) M :=
  (far_sum (Q := fun i m => f m = i) (fun m => ⟨fun _ => ⟨f m, rfl⟩, fun _ => trivial⟩) (fun _ _ _ h h' => h.symm.trans h') M).symm

/-- **A strip without moments is not found.** The shares of the others are the same with it and without it, and they sum to one in both cases. -/
theorem vacant (r : Room W) : Vacant W := by
  intro n x hx i e
  obtain _ | n := n
  · exact i.elim0
  let y : Runs n := fun a => x (i.succAbove a)
  have xy : among i.succAboveEmb y = x := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a, h⟩
    · rw [h, e]; exact among_not _ _ fun ⟨a, ha⟩ => Fin.succAbove_ne i a ha
    · rw [h]; exact among_at i.succAboveEmb y a
  have hy : NotAll y := by
    obtain ⟨j, hj⟩ := hx
    rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨a, h⟩
    · exact absurd (by rw [h, e]; simp [comesTo]) hj
    · exact ⟨a, by rwa [h] at hj⟩
  have each : ∀ c, Tendsto (fun M => Often.part (W.found x hx) (i.succAbove c) M - Often.part (W.found y hy) c M) atTop (𝓝 0) := fun c => by
    have := r i y hy c
    rwa [found_same xy _ hx] at this
  have all := tendsto_finsetSum Finset.univ fun c _ => each c
  rw [Finset.sum_const_zero] at all
  have := all.neg; rw [neg_zero] at this
  refine this.congr fun M => ?_
  have a := all_in_all (W.found x hx) M
  have b := all_in_all (W.found y hy) M
  rw [Fin.sum_univ_succAbove _ i] at a
  rw [Finset.sum_sub_distrib, b, ← a]; ring

theorem among_trans {m k : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin k) (x : Runs n) : among (e.trans f) x = among f (among e x) := by
  funext i
  by_cases h : ∃ b, f b = i
  · obtain ⟨b, rfl⟩ := h
    rw [among_at]
    by_cases h' : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h'; rw [among_at]; exact among_at (e.trans f) x a
    · rw [among_not _ _ h', among_not]
      rintro ⟨a, ha⟩; exact h' ⟨a, f.injective ha⟩
  · rw [among_not _ _ h, among_not]
    rintro ⟨a, ha⟩; exact h ⟨e a, ha⟩

theorem both_to_self (a : ℕ → ℝ) : AsOften a a := by simp [AsOften]

theorem Keeps.trans {m k : ℕ} {e : Fin n ↪ Fin m} {f : Fin m ↪ Fin k} (he : Keeps W e) (hf : Keeps W f) : Keeps W (e.trans f) := fun x hx c => by
  have a := hf (among e x) (among_left e hx) (e c)
  have b := he x hx c
  have s := a.add b
  rw [add_zero] at s
  rw [found_same (among_trans e f x) _ (among_left f (among_left e hx))]
  exact s.congr fun M => sub_add_sub_cancel _ _ _

theorem keeps_up (r : Room W) (n d : ℕ) : ∀ (m : ℕ) (h : n ≤ m), m = n + d → Keeps W (Fin.castLEEmb h) := by
  induction d with
  | zero =>
    intro m h e
    obtain rfl : m = n := e
    intro x hx c
    have : among (Fin.castLEEmb h) x = x := by funext i; exact among_at (Fin.castLEEmb h) x i
    rw [found_same this _ hx]
    show AsOften _ (Often.part (W.found x hx) c)
    exact both_to_self _
  | succ d ih =>
    intro m h e
    obtain rfl : m = n + d + 1 := e
    have last : Fin.castLEEmb (Nat.le_succ (n + d)) = (Fin.last (n + d)).succAboveEmb := by ext a; simp
    have one : Keeps W (Fin.castLEEmb (Nat.le_succ (n + d))) := by rw [last]; exact r _
    have eq : Fin.castLEEmb h = (Fin.castLEEmb (Nat.le_add_right n d)).trans (Fin.castLEEmb (Nat.le_succ (n + d))) := by ext a; simp
    rw [eq]; exact (ih _ _ rfl).trans one

/-- the fourth condition of `FromTheSums.lean` -/
theorem pad (r : Room W) : FourOrMore.Pad W := fun n h x hx c => keeps_up r n (4 - n) 4 h.le (by omega) x hx c

/-- **Born's rule for the strip at which a system is found, from three conditions.** -/
theorem born_from_three (p : FixedByTheSums W) (e : AmongTheOthers W) (r : Room W) (x : Runs n) (hx : NotAll x) (c : Fin n) :
    Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) :=
  born_where_it_is_found p (vacant r) e (pad r) x hx c

theorem shares_among {m : ℕ} (e : Fin n ↪ Fin m) (x : Runs n) (c : Fin n) : shares (among e x) (e c) = shares x c := by
  rw [shares_heft, shares_heft, among_at, sum_among e x heft (by decide)]

/-- **The three conditions are equivalent to it.** -/
theorem born_iff_three (W : Often.World) :
    (FixedByTheSums W ∧ AmongTheOthers W ∧ Room W) ↔
      ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  refine ⟨fun ⟨p, e, r⟩ _ x hx c => born_from_three p e r x hx c, fun all => ?_⟩
  obtain ⟨p, _, e, _⟩ := the_four_from_the_weights all
  exact ⟨p, e, fun i x hx c => both_to (all _ _ _) (by rw [shares_among]; exact all x hx c)⟩

/-- the shares of every visibility satisfy `Room` -/
theorem mixed_room (a b : ℕ) (h : a ≤ b) (b0 : 0 < b) : Room (mixed a b h b0).world := fun i x hx c => by
  rw [Weights.as_often, mixed_share a b h b0 _ (among_left _ hx), mixed_share a b h b0 _ hx, shares_among, among_at, lengths_among]

theorem even_room : Room even.world := fun i x hx c => by
  classical
  rw [Weights.as_often]
  have s := sum_among i.succAboveEmb x (fun l => if comesTo l = 0 then 0 else 1) (by simp [comesTo])
  unfold Weights.share even
  simp only [among_at]
  congr 2

/-- **None of the three can be omitted.** Without the first, the moments can simply be counted. Without the second, the strips can have equal shares. Without the third, the first strip can be found every time. -/
theorem none_can_be_left_out :
    (∃ W : Often.World, ¬ FixedByTheSums W ∧ AmongTheOthers W ∧ Room W) ∧
    (∃ W : Often.World, FixedByTheSums W ∧ ¬ AmongTheOthers W ∧ Room W) ∧
    (∃ W : Often.World, FixedByTheSums W ∧ AmongTheOthers W ∧ ¬ Room W) :=
  ⟨⟨_, fun f => absurd ((first_iff_one 0 1 (Nat.zero_le _) one_pos).1 f) (by norm_num),
      (three_for_every_visibility 0 1 (Nat.zero_le _) one_pos).2.1, mixed_room 0 1 _ _⟩,
    ⟨_, evenly_has_three.1, evenly_has_three.2.2.2, even_room⟩,
    ⟨_, first_strip_has_three.1, first_strip_has_three.2.1, fun r => first_strip_has_three.2.2.2 (vacant r)⟩⟩

end Minimal.Stages.Own.Two.Traces.Needed
