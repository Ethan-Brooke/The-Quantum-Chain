/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import RecordStays

/-! **Which of the conditions on a record that stays can't be left out.** Four rules that keep all but one. -/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- shares by any weight of what a strip had -/
noncomputable def by' (W : List (Bool × Bool) → ℝ) (x : Runs n) (o : Fin n) : ℝ := W (x o) / ∑ s, W (x s)

/-- **what every such rule keeps:** one moment can be found and none can't, nothing keeps the order, and two questions can be asked in either order -/
structure Common (q : Runs n → Fin n → ℝ) : Prop where
  share : ∀ x o, 0 ≤ q x o
  found : ∀ x s m, x s = [m] → 0 < q x s
  nothing : ∀ x s, x s = [] → q x s = 0
  order : ∀ x y, (∀ s, comesTo (x s) = comesTo (y s) ∧ (x s).length = (y s).length) → q x = q y
  either : ∀ x s o, s ≠ o → q x o * (1 - q (only o x) s) = (1 - q x s) * q (without s x) o
def Step' (q : Runs n → Fin n → ℝ) : Prop := ∀ x, q (fun s => (x s).map turn) = q x
def Round' (q : Runs n → Fin n → ℝ) : Prop := ∀ x, q (fun s => again (x s)) = q x
def Mirror' (q : Runs n → Fin n → ℝ) : Prop := ∀ a b c d x, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = []) →
    q (mirrors a b c d x) a + q (mirrors a b c d x) b = q x a + q x b

theorem all_of_them (q : Runs n → Fin n → ℝ) : ARecordStays q ↔ Common q ∧ Step' q ∧ Round' q ∧ Mirror' q :=
  ⟨fun h => ⟨⟨h.share, h.found, h.nothing, h.order, h.either⟩, h.step, h.round, h.mirror⟩, fun ⟨c, s, r, m⟩ => ⟨c.share, c.found, c.nothing, c.order, c.either, s, r, m⟩⟩

theorem common_by (W : List (Bool × Bool) → ℝ) (W0 : ∀ l, 0 ≤ W l) (Wn : W [] = 0) (W1 : ∀ m, 0 < W [m]) (Wo : ∀ l r, comesTo l = comesTo r → l.length = r.length → W l = W r) : Common (by' (n := n) W) where
  share x o := div_nonneg (W0 _) (Finset.sum_nonneg fun _ _ => W0 _)
  found x s m e := by
    have p : 0 < W (x s) := by rw [e]; exact W1 m
    exact div_pos p (lt_of_lt_of_le p (Finset.single_le_sum (f := fun t => W (x t)) (fun _ _ => W0 _) (Finset.mem_univ s)))
  nothing x s e := by simp [by', e, Wn]
  order x y e := by funext o; simp only [by', fun s => Wo _ _ (e s).1 (e s).2]
  either x s o so := by
    have z : by' W (only o x) s = 0 := by simp [by', only, so, Wn]
    rw [z, sub_zero, mul_one]
    have w : ∑ t, W (without s x t) = ∑ t, W (x t) - W (x s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ (fun t => W (x t)) (Finset.mem_univ s)]
      rw [Finset.sum_congr rfl fun t ht => by rw [without, Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
      simp [without, Wn]
    unfold by'; rw [w, show without s x o = x o by simp [without, so.symm]]
    have os : W (x o) ≤ ∑ t, W (x t) - W (x s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun t => W (x t)) (fun _ _ => W0 _) (Finset.mem_erase.2 ⟨so.symm, Finset.mem_univ o⟩)
    have o0 := W0 (x o); have s0 := W0 (x s)
    by_cases u : ∑ t, W (x t) - W (x s) = 0
    · have : W (x o) = 0 := by linarith
      simp [this]
    · have t : ∑ t, W (x t) ≠ 0 := by intro t; apply u; linarith
      field_simp
theorem step_by (W : List (Bool × Bool) → ℝ) (h : ∀ l, W (l.map turn) = W l) : Step' (by' (n := n) W) := fun x => by funext o; simp only [by', h]
theorem round_by (W : List (Bool × Bool) → ℝ) (h : ∀ l, W (again l) = W l) : Round' (by' (n := n) W) := fun x => by funext o; simp only [by', h]
theorem mirror_by (W : List (Bool × Bool) → ℝ) (Wn : W [] = 0) (h : ∀ l r, W (l ++ r) + W (l ++ r.map away) = 2 * (W l + W r)) : Mirror' (by' (n := n) W) := fun a b c d x ab ac ad bc bd cd ot => by
  have tot : ∀ y : Runs n, (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → y s = []) → ∑ s, W (y s) = (W (y a) + W (y b)) + (W (y c) + W (y d)) := fun y hy => by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) fun s _ hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; rw [hy s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, Wn]]
    rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]; ring
  unfold by'
  rw [tot x ot, tot (mirrors a b c d x) fun s h1 h2 h3 h4 => by simp [mirrors, h1, h2, h3, h4, ot s h1 h2 h3 h4]]
  simp only [mirrors, if_true, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, if_false]
  rw [← add_div, ← add_div, h, h, ← mul_add, mul_div_mul_left _ _ (two_ne_zero)]

/-! ## The three rules -/
/-- each way by itself -/
def eachWay (l : List (Bool × Bool)) : ℝ := l.length
/-- one side counted double -/
noncomputable def lopsided (l : List (Bool × Bool)) : ℝ := 2 * (comesTo l).re ^ 2 + (comesTo l).im ^ 2
/-- the fourth power -/
noncomputable def fourth (l : List (Bool × Bool)) : ℝ := normSq (comesTo l) ^ 2

theorem comesTo_again (l : List (Bool × Bool)) : comesTo (again l) = comesTo l := by
  unfold again; split_ifs with e
  · rw [e]
  · rw [comesTo_two, comesTo_cycle, add_zero]
theorem comesTo_one (m : Bool × Bool) : comesTo [m] = val m := by simp [comesTo]
/-- the run that shows it: one strip with the moments `l`, and one with `r` -/
def pairOf (a b : Fin n) (l r : List (Bool × Bool)) : Runs n := fun s => if s = a then l else if s = b then r else []
theorem share_of_pair (W : List (Bool × Bool) → ℝ) (Wn : W [] = 0) {a b : Fin n} (ab : a ≠ b) (l r) : by' W (pairOf a b l r) a = W l / (W l + W r) := by
  have : ∑ s, W (pairOf a b l r s) = W l + W r := by
    rw [Finset.sum_eq_add a b ab (fun s _ ne => by simp [pairOf, ne.1, ne.2, Wn]) (by simp) (by simp)]; simp [pairOf, ab.symm]
  unfold by'; rw [this]; simp [pairOf]

/-- **Going round once more can't be left out.** Count each way by itself. All the rest is kept, and one way beside three goes from one in four to five in twelve -/
theorem without_the_round {a b : Fin n} (ab : a ≠ b) : Common (by' (n := n) eachWay) ∧ Step' (by' (n := n) eachWay) ∧ Mirror' (by' (n := n) eachWay) ∧
    by' eachWay (pairOf a b [(true, true)] [(true, true), (true, true), (false, false)]) a = 1 / 4 ∧
    by' eachWay (fun s => again (pairOf a b [(true, true)] [(true, true), (true, true), (false, false)] s)) a = 5 / 12 := by
  have n0 : eachWay [] = 0 := by simp [eachWay]
  refine ⟨common_by eachWay (fun l => by simp [eachWay]) n0 (fun m => by simp [eachWay]) (fun l r _ e => by simp [eachWay, e]), step_by eachWay (fun l => by simp [eachWay]), mirror_by eachWay n0 (fun l r => by simp [eachWay]; ring), ?_, ?_⟩
  · rw [share_of_pair eachWay n0 ab]; norm_num [eachWay]
  · have : (fun s => again (pairOf a b [(true, true)] [(true, true), (true, true), (false, false)] s)) = pairOf a b (again [(true, true)]) (again [(true, true), (true, true), (false, false)]) := by
      funext s; unfold pairOf; split_ifs <;> simp [again]
    rw [this, share_of_pair eachWay n0 ab, again, again, if_neg (by simp), if_neg (by simp)]; norm_num [eachWay, cycle]

/-- **Nor can the step.** Count one side double. A strip at `11, 01` beside a strip at `11`: after a step of both the share is another one -/
theorem without_the_step {a b : Fin n} (ab : a ≠ b) : Common (by' (n := n) lopsided) ∧ Round' (by' (n := n) lopsided) ∧ Mirror' (by' (n := n) lopsided) ∧
    by' lopsided (pairOf a b [(true, true), (true, false)] [(true, true)]) a = 8 / 11 ∧
    by' lopsided (fun s => (pairOf a b [(true, true), (true, false)] [(true, true)] s).map turn) a = 4 / 7 := by
  have n0 : lopsided [] = 0 := by simp [lopsided, comesTo]
  refine ⟨common_by lopsided (fun l => by unfold lopsided; positivity) n0 (fun m => ?_) (fun l r e _ => by simp only [lopsided, e]), round_by lopsided (fun l => by simp only [lopsided, comesTo_again]), mirror_by lopsided n0 (fun l r => ?_), ?_, ?_⟩
  · rw [lopsided, comesTo_one]; obtain ⟨p, q⟩ := m; cases p <;> cases q <;> norm_num [val]
  · simp only [lopsided, comesTo_two, comesTo_away, add_re, add_im, neg_re, neg_im]; ring
  · rw [share_of_pair lopsided n0 ab]; norm_num [lopsided, comesTo, val]
  · have : (fun s => (pairOf a b [(true, true), (true, false)] [(true, true)] s).map turn) = pairOf a b [(false, true), (true, true)] [(false, true)] := by
      funext s; unfold pairOf; split_ifs <;> simp [turn]
    rw [this, share_of_pair lopsided n0 ab]; norm_num [lopsided, comesTo, val]

/-- **Nor can the mirrors.** Take the fourth power. One moment beside one: half and half. Behind the mirrors, where the first pair had one moment on each side and the second had one on one side, the share of the first pair goes from two in three to four in five -/
theorem without_the_mirrors {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Common (by' (n := n) fourth) ∧ Step' (by' (n := n) fourth) ∧ Round' (by' (n := n) fourth) ∧ ¬ Mirror' (by' (n := n) fourth) := by
  have n0 : fourth [] = 0 := by simp [fourth, comesTo]
  refine ⟨common_by fourth (fun l => by unfold fourth; positivity) n0 (fun m => ?_) (fun l r e _ => by simp only [fourth, e]), step_by fourth (fun l => by simp [fourth, comesTo_turned, normSq_mul]), round_by fourth (fun l => by simp only [fourth, comesTo_again]), fun h => ?_⟩
  · rw [fourth, comesTo_one]; obtain ⟨p, q⟩ := m; cases p <;> cases q <;> norm_num [val, normSq_apply]
  · let x : Runs n := fun s => if s = a then [(true, true)] else if s = b then [(true, true)] else if s = c then [(true, true)] else []
    have ot : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = [] := fun s h1 h2 h3 _ => by simp [x, h1, h2, h3]
    have e := h a b c d x ab ac ad bc bd cd ot
    have tot : ∀ y : Runs n, (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → y s = []) → ∑ s, fourth (y s) = (fourth (y a) + fourth (y b)) + (fourth (y c) + fourth (y d)) := fun y hy => by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) fun s _ hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; rw [hy s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, n0]]
      rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]; ring
    unfold by' at e
    rw [tot x ot, tot (mirrors a b c d x) fun s h1 h2 h3 h4 => by simp [mirrors, h1, h2, h3, h4, ot s h1 h2 h3 h4]] at e
    have f1 : fourth [(true, true)] = 4 := by norm_num [fourth, comesTo, val, normSq_apply]
    have f2 : fourth [(true, true), (true, true)] = 64 := by norm_num [fourth, comesTo, val, normSq_apply]
    have f3 : fourth [(true, true), (false, false)] = 0 := by norm_num [fourth, comesTo, val, normSq_apply]
    simp [mirrors, x, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, away, turn, f1, f2, f3, n0] at e
    norm_num at e

/-! ## The order of two questions -/
theorem two_alike_come_to_eight : normSq (comesTo [(true, true), (true, true)]) = 8 := by norm_num [comesTo, val, normSq_apply]
theorem one_comes_to_two : normSq (comesTo [(true, true)]) = 2 := by norm_num [comesTo, val, normSq_apply]
open Classical in
/-- by the squares, but where more than four strips have had moments all those alike -/
noncomputable def crowd (x : Runs n) (o : Fin n) : ℝ := if 4 < (Finset.univ.filter fun s => x s ≠ []).card then (if x o = [] then 0 else 1 / (Finset.univ.filter fun s => x s ≠ []).card) else shares x o

theorem crowd_same {x y : Runs n} (e : ∀ s, y s = [] ↔ x s = []) (h : shares y = shares x) : crowd y = crowd x := by
  classical
  have : (Finset.univ.filter fun s => y s ≠ []) = Finset.univ.filter fun s => x s ≠ [] := Finset.filter_congr fun s _ => not_congr (e s)
  funext o; simp only [crowd, this, h, e o]

/-- **Nor, with five strips or more, can the two questions be left out:** all the other conditions hold, and the shares are not the squares -/
theorem without_the_two_questions (five : 5 ≤ n) : ∃ q : Runs n → Fin n → ℝ,
    ((∀ x o, 0 ≤ q x o) ∧ (∀ x s m, x s = [m] → 0 < q x s) ∧ (∀ x s, x s = [] → q x s = 0) ∧ (∀ x y, (∀ s, comesTo (x s) = comesTo (y s) ∧ (x s).length = (y s).length) → q x = q y)) ∧
    Step' q ∧ Round' q ∧ Mirror' q ∧ ∃ x o s, q x o = q x s ∧ normSq (comesTo (x o)) = 8 ∧ normSq (comesTo (x s)) = 2 ∧ 0 < q x o := by
  classical
  have S := the_squares_keep_it (n := n)
  refine ⟨crowd, ⟨fun x o => ?_, fun x s m e => ?_, fun x s e => ?_, fun x y e => ?_⟩, fun x => ?_, fun x => ?_, fun a b c d x ab ac ad bc bd cd ot => ?_, ?_⟩
  · unfold crowd; split_ifs
    · exact le_rfl
    · positivity
    · exact S.share x o
  · unfold crowd; rw [if_neg (by rw [e]; simp : ¬ x s = [])]; split_ifs with h
    · have : (0 : ℝ) < (Finset.univ.filter fun s => x s ≠ []).card := by exact_mod_cast (by omega : 0 < (Finset.univ.filter fun s => x s ≠ []).card)
      positivity
    · exact S.found x s m e
  · unfold crowd; rw [if_pos e]; split_ifs
    · rfl
    · exact S.nothing x s e
  · exact crowd_same (fun s => by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, (e s).2]) (S.order _ _ e)
  · exact crowd_same (fun s => by simp) (S.step x)
  · exact crowd_same (fun s => by unfold again; split_ifs with h <;> simp [h]) (S.round x)
  · have few : ∀ y : Runs n, (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → y s = []) → ¬ 4 < (Finset.univ.filter fun s => y s ≠ []).card := fun y hy => by
      have : (Finset.univ.filter fun s => y s ≠ []) ⊆ {a, b, c, d} := fun s hs => by
        by_contra k; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at k
        exact (Finset.mem_filter.1 hs).2 (hy s k.1 k.2.1 k.2.2.1 k.2.2.2)
      exact Nat.not_lt.2 ((Finset.card_le_card this).trans Finset.card_le_four)
    have m1 : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → mirrors a b c d x s = [] := fun s h1 h2 h3 h4 => by simp [mirrors, h1, h2, h3, h4, ot s h1 h2 h3 h4]
    unfold crowd; rw [if_neg (few _ ot), if_neg (few _ ot), if_neg (few _ m1), if_neg (few _ m1)]
    exact S.mirror a b c d x ab ac ad bc bd cd ot
  · let o : Fin n := ⟨0, by omega⟩; let s : Fin n := ⟨1, by omega⟩
    let x : Runs n := fun t => if t = o then [(true, true), (true, true)] else [(true, true)]
    have os : s ≠ o := fun h => by have := congrArg Fin.val h; simp [s, o] at this
    have all : (Finset.univ.filter fun t => x t ≠ []) = Finset.univ := Finset.filter_true_of_mem fun t _ => by simp only [x]; split_ifs <;> simp
    have big : 4 < (Finset.univ.filter fun t => x t ≠ []).card := by rw [all]; simp; omega
    have eo : x o = [(true, true), (true, true)] := if_pos rfl
    have es : x s = [(true, true)] := if_neg os
    have no : x o ≠ [] := by rw [eo]; exact List.cons_ne_nil _ _
    have ns : x s ≠ [] := by rw [es]; exact List.cons_ne_nil _ _
    have co : crowd x o = 1 / (Finset.univ.filter fun s => x s ≠ []).card := by unfold crowd; rw [if_pos big, if_neg no]
    have cs : crowd x s = 1 / (Finset.univ.filter fun s => x s ≠ []).card := by unfold crowd; rw [if_pos big, if_neg ns]
    refine ⟨x, o, s, co.trans cs.symm, ?_, ?_, ?_⟩
    · rw [eo]; exact two_alike_come_to_eight
    · rw [es]; exact one_comes_to_two
    · rw [co]
      have : (0 : ℝ) < (Finset.univ.filter fun s => x s ≠ []).card := by exact_mod_cast (by omega : 0 < (Finset.univ.filter fun s => x s ≠ []).card)
      exact one_div_pos.2 this

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.all_of_them
#print axioms Minimal.Stages.Own.without_the_round
#print axioms Minimal.Stages.Own.without_the_step
#print axioms Minimal.Stages.Own.without_the_mirrors
#print axioms Minimal.Stages.Own.without_the_two_questions
