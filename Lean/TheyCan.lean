/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import HowTwoComeToShare

/-!
# When two systems together can make a turn that neither makes alone

1. *They can.* The page's own first move is one step of one place. One step of one place of the whole is a turn of the two together that neither makes alone. Three more undo it (`they_can`).
2. *It is the same as taking note.* With a mirror before and after, a note is a half turn where they meet, and a half turn there is a note (`a_note_is_a_turn`, `a_turn_is_a_note`). This is the relation between a controlled exchange and a controlled phase.
3. *It is the same as being able to tell.* Let the turn always come between what is done to the one and the look at the other. Then what is done to the one leaves no trace at the other if and only if the turn is one that each makes alone (`no_trace_through_a_turn`).
4. *Only where they meet.* If whatever is done is done at some place, to whoever is there, then two that have no place in common share nothing by it (`apart_they_share_nothing`). And what they could do apart, they can do by going to meet (`by_going_to_meet`).

*Words.* Two systems together are one system with a *place* for each pair of places, one of the first's and one of the second's. That is assumed here. In the paper it is the theorem on tensor products, for systems that are contained in a larger one. The other words are those of `WhatIsDoneElsewhere`.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Share
open Simple (turn val)
variable {a b n : ℕ}

/-! ## 1. They can -/

/-- **the page's own move:** one step of one place -/
def oneStep (s : Fin n) : Doing n := ⟨1, fun t => if t = s then 1 else 0⟩
/-- one step at the pair `i₀`, `j₀`, and nothing elsewhere -/
def there (i₀ : Fin a) (j₀ : Fin b) (m : ℕ) : Fin a → Fin b → ℕ := fun i j => if i = i₀ ∧ j = j₀ then m else 0
theorem pair_is (s : Fin (a * b)) (i₀ : Fin a) (j₀ : Fin b) : s = two i₀ j₀ ↔ firstOf s = i₀ ∧ secondOf s = j₀ := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩; exact (two_of s).symm
/-- a step of one place of the whole is a turn that goes by where both are -/
theorem the_whole_takes_a_step (i₀ : Fin a) (j₀ : Fin b) : oneStep (two i₀ j₀) = turning (there i₀ j₀ 1) := by
  unfold oneStep turning there; simp only [pair_is]
/-- a step of one place of the first alone is a step of every pair it is in -/
theorem the_one_takes_a_step (i₀ : Fin a) : toFirst b (oneStep i₀) = turning (fun i _ => if i = i₀ then 1 else 0) := by
  unfold toFirst oneStep turning; congr 1; ext s; simp
/-- no two turns, one for each, add up to it -/
theorem neither_alone (ha : 2 ≤ a) (hb : 2 ≤ b) (i₀ : Fin a) (j₀ : Fin b) {m : ℕ} (hm : m % 4 ≠ 0) : ¬ ∃ (f : Fin a → ℕ) (g : Fin b → ℕ), ∀ i j, there i₀ j₀ m i j % 4 = (f i + g j) % 4 := by
  rintro ⟨f, g, h⟩
  have := Fin.nontrivial_iff_two_le.2 ha; have := Fin.nontrivial_iff_two_le.2 hb
  obtain ⟨i, hi⟩ := exists_ne i₀; obtain ⟨j, hj⟩ := exists_ne j₀
  have h1 := h i₀ j₀; have h2 := h i j; have h3 := h i₀ j; have h4 := h i j₀
  simp only [there, hi, hj, and_self, and_true, and_false, if_true, if_false] at h1 h2 h3 h4
  omega
/-- **They can.** With two places each or more, one step of one place of the whole is a turn that neither makes alone. It makes some two that had nothing in common share something. And three more steps undo it -/
theorem they_can (ha : 2 ≤ a) (hb : 2 ≤ b) (i₀ : Fin a) (j₀ : Fin b) :
    (¬ ∃ (f : Fin a → ℕ) (g : Fin b → ℕ), oneStep (two i₀ j₀) = turning fun i j => f i + g j) ∧
    (∃ z : Fin (a * b) → ℂ, Separate z ∧ ¬ Separate (sums [oneStep (two i₀ j₀)] z)) ∧
    ∀ z : Fin (a * b) → ℂ, (sums [oneStep (two i₀ j₀)])^[4] z = z := by
  refine ⟨?_, ?_, fun z => ?_⟩
  · rintro ⟨f, g, h⟩
    refine neither_alone ha hb i₀ j₀ (m := 1) (by norm_num) ⟨f, g, fun i j => ?_⟩
    rw [the_whole_takes_a_step] at h
    have := congrFun (congrArg Doing.steps h) (two i j); simp only [turning, first_two, second_two] at this; rw [this]
  · by_contra no; push Not at no
    exact neither_alone ha hb i₀ j₀ (m := 1) (by norm_num) ((turns_that_add _ i₀ j₀).1 fun z hz => the_whole_takes_a_step i₀ j₀ ▸ no z hz)
  · funext s
    have one : ∀ w : Fin (a * b) → ℂ, sums [oneStep (two i₀ j₀)] w = fun s => I ^ (if s = two i₀ j₀ then 1 else 0) * w s := fun w => by funext s; simp [sums, oneStep]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, one]
    split_ifs
    · linear_combination z s * I_pow_four
    · simp

/-! ## 2. The same as taking note -/

theorem second_smul (K : List (Doing b)) (c : ℂ) (z : Fin (a * b) → ℂ) : sums (K.map (toSecond a)) (c • z) = c • sums (K.map (toSecond a)) z := funext fun s => sums_smul _ c z s
theorem mirrored (z : Fin (n * 2) → ℂ) (i : Fin n) (j : Fin 2) : sums ((pattern mirror).map (toSecond n)) z (two i j) = 2 * (z (two i 0) + (if j = 0 then 1 else -1) * z (two i 1)) := by
  have n1 : num 1 = 1 := by simp [num]
  have n2 : num (-1) = -1 := by simp [num]
  rw [sums_second, pattern_does, Fin.sum_univ_two]; fin_cases j <;> simp [mirror, n1, n2]
theorem note_does (c : Fin n) (z : Fin (n * 2) → ℂ) (i : Fin n) (j : Fin 2) : sums [note c] z (two i j) = z (two i (j + noteOf c i)) := by simp [sums, note]
/-- **A mirror, a note and a mirror are a half turn where they meet** (eight times over) -/
theorem a_note_is_a_turn (c : Fin n) (z : Fin (n * 2) → ℂ) :
    sums ((pattern mirror).map (toSecond n)) (sums [note c] (sums ((pattern mirror).map (toSecond n)) z)) = (8 : ℂ) • sums [turning (there c 1 2)] z := by
  funext s; obtain ⟨i, j, rfl⟩ : ∃ i j, s = two i j := ⟨firstOf s, secondOf s, (two_of s).symm⟩
  rw [mirrored, note_does, note_does, mirrored, mirrored, Pi.smul_apply, turning_does]
  by_cases ic : i = c <;> fin_cases j <;> simp [noteOf, there, ic] <;> ring
/-- **And a mirror, a half turn where they meet and a mirror are a note** -/
theorem a_turn_is_a_note (c : Fin n) (z : Fin (n * 2) → ℂ) :
    sums ((pattern mirror).map (toSecond n)) (sums [turning (there c 1 2)] (sums ((pattern mirror).map (toSecond n)) z)) = (8 : ℂ) • sums [note c] z := by
  funext s; obtain ⟨i, j, rfl⟩ : ∃ i j, s = two i j := ⟨firstOf s, secondOf s, (two_of s).symm⟩
  rw [mirrored, turning_does, turning_does, mirrored, mirrored, Pi.smul_apply, note_does]
  by_cases ic : i = c <;> fin_cases j <;> simp [noteOf, there, ic] <;> ring

/-! ## 3. The same as being able to tell -/

/-- `m` steps of `j'`, and then a mirror for `j` and `j'`; the others only grow by as much -/
def aimed (j j' : Fin b) (m : ℕ) : List (Doing b) := [⟨1, fun s => if s = j' then 2 + m else 0⟩, ⟨Equiv.swap j j', fun s => if s = j then m else if s = j' then 0 else 1⟩]
theorem aimed_does {j j' : Fin b} (jj : j ≠ j') (m : ℕ) (z : Fin b → ℂ) : sums (aimed j j' m) z j = z j + I ^ m * z j' := by simp [sums, aimed, jj]
theorem aimed_goes_back {j j' : Fin b} (jj : j ≠ j') (m : ℕ) (z : Fin b → ℂ) : sums ((aimed j j' m).map Doing.back) (sums (aimed j j' m) z) = fun s => ((2 : ℕ) : ℂ) * z s := by
  have f := four_steps m
  funext s
  by_cases h : s = j
  · subst h; simp [sums, aimed, Doing.back, jj, jj.symm, one_back, pow_add]; ring
  · by_cases h' : s = j'
    · subst h'
      simp only [sums, aimed, Doing.back, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_back, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.Perm.one_apply, if_true, if_neg h, if_neg jj, add_zero, pow_zero, one_mul]
      have e : I ^ (3 * (2 + m)) = -(I ^ (3 * m)) := by rw [mul_add, pow_add, show 3 * 2 = 6 by rfl, I_six]; ring
      rw [e, pow_add, I_sq]; push_cast; linear_combination (2 * z s) * f
    · simp [sums, aimed, Doing.back, h, h', one_back, Equiv.swap_apply_of_ne_of_ne h h', I_pow_three]; linear_combination (-z s) * I_mul_I
theorem aimed_loses_nothing {j j' : Fin b} (jj : j ≠ j') (m : ℕ) : NothingLost (aimed j j' m) := nothing_lost two_pos (aimed_goes_back jj m)

/-- what is done to the one and what is done to the other may change places -/
theorem either_order (F : List (Doing a)) (K : List (Doing b)) (z : Fin (a * b) → ℂ) : sums (K.map (toSecond a)) (sums (F.map (toFirst b)) z) = sums (F.map (toFirst b)) (sums (K.map (toSecond a)) z) := by
  have zero : ∀ j, sums K (fun _ => (0 : ℂ)) j = 0 := fun j => by simp [sums]
  have go : ∀ (F : List (Doing a)) (w : Fin b → Fin a → ℂ) (i : Fin a) (j : Fin b), sums K (fun l => sums F (w l) i) j = sums F (fun k => sums K (fun l => w l k) j) i := by
    intro F w i j; induction F with
    | nil => simp only [sums, List.map_nil, List.sum_nil] at zero ⊢; exact zero j
    | cons P F ih =>
      have c : ∀ v : Fin a → ℂ, sums (P :: F) v i = I ^ P.steps i * v (P.src i) + sums F v i := fun v => by simp [sums]
      simp only [c]; rw [← ih, ← sums_smul, ← sums_add]; rfl
  funext s; obtain ⟨i, j, rfl⟩ : ∃ i j, s = two i j := ⟨firstOf s, secondOf s, (two_of s).symm⟩
  rw [sums_second, sums_first]; simp only [sums_first, sums_second]; exact go F (fun l k => z (two k l)) i j

theorem same_shares {x y : Runs n} (h : amp x = amp y) : shares x = shares y := by
  funext s; have e : ∀ s, comesTo (x s) = comesTo (y s) := fun s => congrFun h s
  simp only [shares, e]

/-- **No trace through a turn.** Something is done to the one, then the two make the turn `k`, and then the other is asked. What was done to the one makes no difference, whatever it was and whatever is asked, if and only if `k` is a turn for the one's place and a turn for the other's, added -/
theorem no_trace_through_a_turn (four : 4 ≤ a * b) (k : Fin a → Fin b → ℕ) (i₀ : Fin a) (j₀ : Fin b) :
    (∀ (F : List (Doing a)) (K : List (Doing b)) (x : Runs (a * b)), NothingLost F → NothingLost K → NotAll x → ∀ j,
      atSecond shares (allOf (K.map (toSecond a)) (allOf [turning k] (allOf (F.map (toFirst b)) x))) j = atSecond shares (allOf (K.map (toSecond a)) (allOf [turning k] x)) j) ↔
    ∃ (f : Fin a → ℕ) (g : Fin b → ℕ), ∀ i j, k i j % 4 = (f i + g j) % 4 := by
  constructor
  · intro h
    refine (turns_that_add k i₀ j₀).1 ((no_turn_round k).2 fun i i' j j' => ?_)
    by_cases ii : i = i'
    · subst ii; omega
    by_cases jj : j = j'
    · subst jj; omega
    let x : Runs (a * b) := fun s => if firstOf s = i ∧ (secondOf s = j ∨ secondOf s = j') then [(true, true)] else []
    let F : List (Doing a) := [⟨Equiv.swap i i', fun _ => 0⟩]
    let m := k i j + 3 * k i j'
    have hF : NothingLost F := nothing_lost one_pos fun z => by funext s; simp [F, sums, Doing.back]
    have xa : ∀ p l, amp x (two p l) = if p = i ∧ (l = j ∨ l = j') then 1 + I else 0 := fun p l => by
      unfold amp; simp only [x, first_two, second_two]; split_ifs <;> simp [comesTo, val]
    have x0 : NotAll x := ⟨two i j, by have := xa i j; unfold amp at this; rw [this]; simpa using one_I⟩
    have e := h F (aimed j j' m) x hF (aimed_loses_nothing jj m) x0 j
    -- the sizes, with and without
    have sz : ∀ y : Runs (a * b), atSecond shares y j = sizeAt y j / ∑ s, normSq (amp y s) := fun y => by unfold atSecond sizeAt shares; rw [Finset.sum_div]; rfl
    have tot : ∀ y : Runs (a * b), ∑ s, normSq (amp (allOf ((aimed j j' m).map (toSecond a)) (allOf [turning k] y)) s) = 2 * ∑ s, normSq (amp y s) := fun y => by
      have w1 := whole (F := [turning k]) (N := 1) (fun x s => by
        rw [comesTo_allOf, (funext (comesTo_allOf [turning k] x) : (fun s => comesTo (allOf [turning k] x s)) = _)]
        simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, turning, add_zero, Equiv.Perm.one_apply, one_back, Nat.cast_one, one_mul]
        rw [← mul_assoc, four_steps, one_mul]) y
      have w2 : ∀ x : Runs (a * b), ∑ s, normSq (amp (allOf ((aimed j j' m).map (toSecond a)) x) s) = 2 * ∑ s, normSq (amp x s) := fun x => by
        rw [all_pairs, all_pairs, Finset.sum_comm, Finset.sum_comm (f := fun j i => normSq (amp x (two i j))), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have := whole (F := aimed j j' m) (N := 2) (fun x s => by
          rw [comesTo_allOf, (funext (comesTo_allOf (aimed j j' m) x) : (fun s => comesTo (allOf (aimed j j' m) x s)) = _), aimed_goes_back jj]) (row x p)
        simp only [amp, second_does]; exact_mod_cast this
      rw [w2]; congr 1; rw [Nat.cast_one, one_mul] at w1; exact w1
    have swapped : ∑ s, normSq (amp (allOf (F.map (toFirst b)) x) s) = ∑ s, normSq (amp x s) := by
      rw [all_pairs, all_pairs]; refine Finset.sum_congr rfl fun l _ => ?_
      simp only [amp_done, sums_first]; rw [← Equiv.sum_comp (Equiv.swap i i') fun p => normSq (amp x (two p l))]
      exact Finset.sum_congr rfl fun p _ => by simp [F, sums]
    have pos := size_pos x0
    rw [sz, sz, tot, tot, swapped, div_left_inj' (by positivity)] at e
    have at_ : ∀ y : Runs (a * b), sizeAt (allOf ((aimed j j' m).map (toSecond a)) (allOf [turning k] y)) j = ∑ p, normSq (I ^ k p j * amp y (two p j) + I ^ m * (I ^ k p j' * amp y (two p j'))) := fun y =>
      Finset.sum_congr rfl fun p _ => by rw [amp_done, sums_second, aimed_does jj, amp_done, turning_does, turning_does]
    rw [at_, at_] at e
    have fx : ∀ p l, amp (allOf (F.map (toFirst b)) x) (two p l) = amp x (two (Equiv.swap i i' p) l) := fun p l => by rw [amp_done, sums_first]; simp [F, sums]
    simp only [fx, xa] at e
    rw [Finset.sum_eq_single i' (fun p _ hp => by
        have : Equiv.swap i i' p ≠ i := fun t => hp ((Equiv.swap i i').injective (t.trans (Equiv.swap_apply_right i i').symm))
        simp [this]) (by simp), Finset.sum_eq_single i (fun p _ hp => by simp [hp]) (by simp)] at e
    simp only [Equiv.swap_apply_right, true_or, or_true, and_self, if_true] at e
    have plus : ∀ A B : ℕ, normSq ((I : ℂ) ^ A + I ^ B) = ![4, 2, 0, 2] ⟨(A + 3 * B) % 4, Nat.mod_lt _ (by norm_num)⟩ := fun A B => by
      have : (I : ℂ) ^ A + I ^ B = I ^ A - I ^ (B + 2) := by rw [pow_add, I_sq]; ring
      rw [this, steps_apart]
      have t : (A + 3 * (B + 2)) % 4 = ((A + 3 * B) % 4 + 2) % 4 := by omega
      simp only [t]
      rcases (by omega : (A + 3 * B) % 4 = 0 ∨ (A + 3 * B) % 4 = 1 ∨ (A + 3 * B) % 4 = 2 ∨ (A + 3 * B) % 4 = 3) with r | r | r | r <;> simp [r]
    have pull : ∀ p, I ^ k p j * (1 + I) + I ^ m * (I ^ k p j' * (1 + I)) = (1 + I) * (I ^ k p j + I ^ (m + k p j')) := fun p => by rw [pow_add]; ring
    rw [pull, pull, normSq_mul, normSq_mul, mul_right_inj' (normSq_pos.2 one_I).ne', plus, plus] at e
    have own : (k i j + 3 * (m + k i j')) % 4 = 0 := by omega
    simp only [own] at e
    have goal : (k i' j + 3 * (m + k i' j')) % 4 = 0 := by
      rcases (by omega : (k i' j + 3 * (m + k i' j')) % 4 = 0 ∨ (k i' j + 3 * (m + k i' j')) % 4 = 1 ∨ (k i' j + 3 * (m + k i' j')) % 4 = 2 ∨ (k i' j + 3 * (m + k i' j')) % 4 = 3) with r | r | r | r
      · exact r
      all_goals (simp [r] at e; try norm_num at e)
    omega
  · rintro ⟨f, g, h⟩ F K x hF hK x0 j
    let f' : List (Doing a) := [⟨1, f⟩]
    let g' : List (Doing b) := [⟨1, g⟩]
    have hf : NothingLost f' := nothing_lost one_pos fun z => by
      funext s; simp only [f', sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, add_zero, Equiv.Perm.one_apply, one_back, Nat.cast_one, one_mul]; rw [← mul_assoc, four_steps, one_mul]
    have hg : NothingLost g' := nothing_lost one_pos fun z => by
      funext s; simp only [g', sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, add_zero, Equiv.Perm.one_apply, one_back, Nat.cast_one, one_mul]; rw [← mul_assoc, four_steps, one_mul]
    have split : ∀ z : Fin (a * b) → ℂ, sums [turning k] z = sums (f'.map (toFirst b)) (sums (g'.map (toSecond a)) z) := fun z => by
      funext s; obtain ⟨p, l, rfl⟩ : ∃ p l, s = two p l := ⟨firstOf s, secondOf s, (two_of s).symm⟩
      rw [turning_does, (steps_alike _ _).2 (h p l), sums_first]; simp only [sums_second]; simp [f', g', sums, pow_add]; ring
    have key : ∀ y : Runs (a * b), NotAll y → atSecond shares (allOf (K.map (toSecond a)) (allOf [turning k] y)) j = atSecond shares (allOf (K.map (toSecond a)) (allOf (g'.map (toSecond a)) y)) j := fun y y0 => by
      have s : shares (allOf (K.map (toSecond a)) (allOf [turning k] y)) = shares (allOf (f'.map (toFirst b)) (allOf (K.map (toSecond a)) (allOf (g'.map (toSecond a)) y))) := same_shares (by
        simp only [amp_done]; rw [split, either_order])
      unfold atSecond; rw [s]
      exact no_trace_at_the_other the_squares_keep_them four hf (still_there (second_loses_nothing hK) (still_there (second_loses_nothing hg) y0)) j
    rw [key _ (still_there (first_loses_nothing hF) x0), key x x0]
    have s : shares (allOf (K.map (toSecond a)) (allOf (g'.map (toSecond a)) (allOf (F.map (toFirst b)) x))) = shares (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) (allOf (g'.map (toSecond a)) x))) := same_shares (by
      simp only [amp_done]; rw [either_order, either_order])
    unfold atSecond; rw [s]
    exact no_trace_at_the_other the_squares_keep_them four hF (still_there (second_loses_nothing hK) (still_there (second_loses_nothing hg) x0)) j

/-! ## 4. Only where they meet -/

/-- **something done at one place, to whoever is there:** `f` steps if only the first is there, `g` if only the second, and `h` if both are -/
structure Here (n : ℕ) where
  place : Fin n
  f : ℕ
  g : ℕ
  h : ℕ
def Here.steps (H : Here n) (i j : Fin n) : ℕ := if i = H.place ∧ j = H.place then H.h else if i = H.place then H.f else if j = H.place then H.g else 0
/-- the whole turn made by many such things, one after the other -/
def allHere (L : List (Here n)) (i j : Fin n) : ℕ := (L.map fun H => H.steps i j).sum
theorem no_square_apart (L : List (Here n)) {i i' j j' : Fin n} (h1 : i ≠ j) (h2 : i' ≠ j') (h3 : i ≠ j') (h4 : i' ≠ j) : allHere L i j + allHere L i' j' = allHere L i j' + allHere L i' j := by
  induction L with
  | nil => simp [allHere]
  | cons H L ih =>
    have one : H.steps i j + H.steps i' j' = H.steps i j' + H.steps i' j := by
      unfold Here.steps
      by_cases a1 : i = H.place <;> by_cases a2 : i' = H.place <;> by_cases b1 : j = H.place <;> by_cases b2 : j' = H.place <;> simp_all
    simp only [allHere, List.map_cons, List.sum_cons] at ih ⊢; omega
/-- **Apart, they share nothing by it.** If the one is only ever at places where the other never is, and whatever is done is done at some place to whoever is there, two that have nothing in common still have nothing in common -/
theorem apart_they_share_nothing (L : List (Here n)) (A B : Fin n → Prop) (apart : ∀ p, ¬ (A p ∧ B p)) {z : Fin (n * n) → ℂ} (hz : Separate z) (only : ∀ i j, z (two i j) ≠ 0 → A i ∧ B j) : Separate (sums [turning (allHere L)] z) := by
  rw [crosswise]; intro i i' j j'
  have c := crosswise.1 hz i i' j j'
  by_cases h1 : z (two i j) * z (two i' j') = 0
  · simp only [turning_does]
    linear_combination I ^ allHere L i j * I ^ allHere L i' j' * h1 - I ^ allHere L i j' * I ^ allHere L i' j * (c.symm.trans h1)
  · have p := only i j (left_ne_zero_of_mul h1); have r := only i' j' (right_ne_zero_of_mul h1)
    have ne : ∀ s t, A s → B t → s ≠ t := fun s t hs ht e => apart s ⟨hs, e ▸ ht⟩
    exact (round_the_square _ hz (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)).2 (by rw [no_square_apart L (ne _ _ p.1 p.2) (ne _ _ r.1 r.2) (ne _ _ p.1 r.2) (ne _ _ r.1 p.2)])
/-- **What they could do apart, they can do by going to meet:** the second goes over to where the first is, they turn there, and it goes back -/
theorem by_going_to_meet (i₀ j₀ : Fin n) (m : ℕ) (z : Fin (n * n) → ℂ) :
    sums ([⟨Equiv.swap j₀ i₀, fun _ => 0⟩].map (toSecond n)) (sums [turning (there i₀ i₀ m)] (sums ([⟨Equiv.swap j₀ i₀, fun _ => 0⟩].map (toSecond n)) z)) = sums [turning (there i₀ j₀ m)] z := by
  funext s; obtain ⟨i, j, rfl⟩ : ∃ i j, s = two i j := ⟨firstOf s, secondOf s, (two_of s).symm⟩
  rw [sums_second, turning_does]
  simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, one_mul]
  have t := turning_does (there i₀ i₀ m) (sums ([⟨Equiv.swap j₀ i₀, fun _ => 0⟩].map (toSecond n)) z) i (Equiv.swap j₀ i₀ j)
  have u := sums_second (a := n) [⟨Equiv.swap j₀ i₀, fun _ => 0⟩] z i (Equiv.swap j₀ i₀ j)
  simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, one_mul, Equiv.swap_apply_self] at t u
  rw [t, u]; congr 2; unfold there
  have : Equiv.swap j₀ i₀ j = i₀ ↔ j = j₀ := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  simp only [this]

end Minimal.Stages.Own.Two.Share
#print axioms Minimal.Stages.Own.Two.Share.they_can
#print axioms Minimal.Stages.Own.Two.Share.the_whole_takes_a_step
#print axioms Minimal.Stages.Own.Two.Share.a_note_is_a_turn
#print axioms Minimal.Stages.Own.Two.Share.a_turn_is_a_note
#print axioms Minimal.Stages.Own.Two.Share.no_trace_through_a_turn
#print axioms Minimal.Stages.Own.Two.Share.apart_they_share_nothing
#print axioms Minimal.Stages.Own.Two.Share.by_going_to_meet
