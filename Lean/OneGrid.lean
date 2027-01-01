/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import RawOnTheGrid

/-!
**The grid of answers, held against what the wider program says of the physical grid.**

That the grid of answers is the grid of physical positions is a reading, and nothing here proves it. What is proved is that the grid of `GridOfAnswers.lean` is as the wider program says that the grid of contexts is, that things which can ever meet are on one grid, and what the order of the axes does to how fast a wave goes.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Three (along)

variable {d : ℕ} (w : Fin d → Fin 3 → ℝ)

/-! ## 1. One grid for all that can meet -/

/-- the places that a thing can get to, when its home is `h` -/
def placesFrom (h : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := Set.range fun r : Run d => h + place w r

theorem place_append (r r' : Run d) : place w (r ++ r') = place w r + place w r' := by rw [place_is, place_is, place_is, tally_append, num_add, drift_add]

/-- a run taken back, hop by hop -/
theorem way_back (r : Run d) : ∃ r' : Run d, place w r' = -place w r := by
  obtain ⟨r', h⟩ := every_tally_is_had (-tally r)
  exact ⟨r', by rw [place_is, place_is, h, num_neg, drift_neg]⟩

/-- **1. One grid, or none in common.** Two things hop by the same rule, each from a home of its own. If there is one place that both can get to, then every place that the one can get to, the other can too -/
theorem one_grid_or_none (h h' : Fin 3 → ℝ) : placesFrom w h = placesFrom w h' ∨ Disjoint (placesFrom w h) (placesFrom w h') := by
  by_cases m : ∃ r s : Run d, h + place w r = h' + place w s
  · left
    have go : ∀ h h' : Fin 3 → ℝ, (∃ r s : Run d, h + place w r = h' + place w s) → placesFrom w h ⊆ placesFrom w h' := by
      rintro h h' ⟨r, s, e⟩ _ ⟨q, rfl⟩
      obtain ⟨r', hr'⟩ := way_back w r
      refine ⟨q ++ (r' ++ s), ?_⟩
      show h' + place w (q ++ (r' ++ s)) = h + place w q
      rw [place_append, place_append, hr']
      have : h' + place w s = h + place w r := e.symm
      calc h' + (place w q + (-place w r + place w s)) = (h' + place w s) + place w q - place w r := by abel
        _ = _ := by rw [this]; abel
    obtain ⟨r, s, e⟩ := m
    exact Set.Subset.antisymm (go h h' ⟨r, s, e⟩) (go h' h ⟨s, r, e.symm⟩)
  · right
    rw [Set.disjoint_left]
    rintro _ ⟨r, rfl⟩ ⟨s, e⟩
    exact m ⟨r, s, e.symm⟩

/-- **2. And the two name its places alike, but for where each began.** Where the places are a grid, there is one fixed difference between the two counts, and it is the same at every place -/
theorem one_difference (g : Goes w) (h h' : Fin 3 → ℝ) (m : ∃ r s : Run d, h + place w r = h' + place w s) :
    ∃ c : Fin d → ℤ, ∀ r s : Run d, h + place w r = h' + place w s ↔ tally s = tally r + c := by
  obtain ⟨r₀, s₀, e₀⟩ := m
  refine ⟨tally s₀ - tally r₀, fun r s => ?_⟩
  obtain ⟨q, hq⟩ := every_tally_is_had (tally r + (tally s₀ - tally r₀))
  have pq : h + place w r = h' + place w q := by
    have : place w q = place w r + (place w s₀ - place w r₀) := by rw [place_is w q, hq, num_add, num_sub, drift_add, drift_sub, ← place_is, ← place_is, ← place_is]
    rw [this]
    calc h + place w r = (h + place w r₀) + place w r - place w r₀ := by abel
      _ = (h' + place w s₀) + place w r - place w r₀ := by rw [e₀]
      _ = _ := by abel
  rw [pq, add_right_inj, (a_grid w g).1, hq, eq_comm]

/-- **3. The rule has to be the same.** Let one thing hop by the three square questions, and another by questions turned a little. Begin both at one place. The second gets at once to a place where the first can never be -/
theorem the_rule_has_to_be_the_same : let w' : Fin 3 → Fin 3 → ℝ := ![![3/5, 4/5, 0], ![-(4/5), 3/5, 0], ![0, 0, 1]]
    (∀ a b, w' a ⬝ᵥ w' b = if a = b then 1 else 0) ∧ ∀ r : Run 3, place axes r ≠ place w' [(0, true)] := by
  intro w'
  refine ⟨fun a b => by fin_cases a <;> fin_cases b <;> simp [w', dotProduct, Fin.sum_univ_three] <;> norm_num, fun r e => ?_⟩
  have h := congrFun e 0
  rw [place_is, drift] at h
  simp [Finset.sum_apply, axes, place, w', num, Fin.sum_univ_three, Pi.single_apply] at h
  have : (5 * tally r 0 : ℤ) = 3 := by exact_mod_cast (by linarith : (5 : ℝ) * (tally r 0 : ℝ) = 3)
  omega

/-! ## 2. What the inputs say of the grid -/

/-- what is on the grid, carried over by `c` -/
def moved (c : Fin d → ℤ) (ψ : (Fin d → ℤ) → Fin 2 → ℂ) : (Fin d → ℤ) → Fin 2 → ℂ := fun t => ψ (t - c)

/-- **4. The rule is the same at every place.** To carry what is there over to another place and then hop is to hop and then carry over -/
theorem the_same_at_every_place (c : Fin d → ℤ) (a : Fin d) (ψ : (Fin d → ℤ) → Fin 2 → ℂ) : hopOn w a (moved c ψ) = moved c (hopOn w a ψ) := by
  funext t; simp only [hopOn, moved]; rw [sub_right_comm t c, show t + Pi.single a 1 - c = t - c + Pi.single a 1 by abel]

/-- **5. One hop gets to a neighbour and no farther** -/
theorem only_to_a_neighbour (a : Fin d) (ψ : (Fin d → ℤ) → Fin 2 → ℂ) (t : Fin d → ℤ) (h : hopOn w a ψ t ≠ 0) : ψ (t - Pi.single a 1) ≠ 0 ∨ ψ (t + Pi.single a 1) ≠ 0 := by
  by_contra c; push Not at c; exact h (by rw [hopOn, c.1, c.2, mulVec_zero, mulVec_zero, add_zero])

/-- **6. It doesn't close on itself.** A run that is home again has hopped as often each way along every axis -/
theorem it_does_not_wrap (g : Goes w) (r : Run d) : place w r = 0 ↔ tally r = 0 := by
  have := (a_grid w g).1 r []; exact this

/-- **7. All that the inputs say of the grid of contexts, of this one.** Let its places be a grid, with nothing to ask of the thing but which way it goes. Then: it has three directions; a place is what its marks tell, and any page can tell that and no more; the rule is the same at every place;
one hop gets to a neighbour and no farther; it doesn't close on itself; and any place can be got to from any other -/
theorem as_the_inputs_say (f : Finitely w) (n : NoRest w) :
    d = 3 ∧
    (∀ {m : ℕ} {σ : Fin m → Equiv.Perm (Fin (d + 1))}, Simple.Joined σ → ∀ r r' : Run d, (∀ S, Simple.self (Simple.done σ S (marks r)) = Simple.self (Simple.done σ S (marks r'))) ↔ place w r = place w r') ∧
    (∀ c a ψ, hopOn w a (moved c ψ) = moved c (hopOn w a ψ)) ∧
    (∀ a ψ t, hopOn w a ψ t ≠ 0 → ψ (t - Pi.single a 1) ≠ 0 ∨ ψ (t + Pi.single a 1) ≠ 0) ∧
    (∀ r : Run d, place w r = 0 ↔ tally r = 0) ∧
    ∀ r r' : Run d, ∃ q : Run d, place w (q ++ r) = place w r' := by
  have g := (goes_iff_finitely w).2 f
  refine ⟨(the_grid w f n).1, fun h r r' => (what_a_page_can_tell h r r').trans ((a_grid w g).1 r r').symm, the_same_at_every_place w, only_to_a_neighbour w, it_does_not_wrap w g, fun r r' => ?_⟩
  obtain ⟨q, hq⟩ := way_back w r
  exact ⟨r' ++ q, by rw [place_append, place_append, hq]; abel⟩

/-! ## 3. How fast a wave goes, and the order of the axes -/

/-- **8. The axes in one order.** One hop along each. Twice the cosine of the angle that a wave is turned by in a step has two parts, and the second is not the same for a wave and the wave the other way -/
theorem in_one_order (a b c : ℝ) : (hop (axes 0) a * hop (axes 1) b * hop (axes 2) c).trace = ((2 * (Real.cos a * Real.cos b * Real.cos c - Real.sin a * Real.sin b * Real.sin c) : ℝ) : ℂ) := by
  simp only [hop]
  generalize Real.cos a = ca, Real.cos b = cb, Real.cos c = cc, Real.sin a = sa, Real.sin b = sb, Real.sin c = sc
  apply Complex.ext <;> simp [ask, axes, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **a cycle there and back:** a hop along each axis in turn, and then in turn back again. What it does to a wave that gains `q a` to a place along axis `a` -/
noncomputable def cycle (q : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := hop (axes 0) (q 0) * hop (axes 1) (q 1) * hop (axes 2) (q 2) * (hop (axes 2) (q 2) * hop (axes 1) (q 1) * hop (axes 0) (q 0))

/-- **9. There and back.** Twice the cosine of the angle that a cycle turns a wave by is now one product, and all three axes come into it alike -/
theorem there_and_back_again (q : Fin 3 → ℝ) : (cycle q).trace = ((2 * ∏ a, Real.cos (2 * q a) : ℝ) : ℂ) := by
  rw [Fin.prod_univ_three, Real.cos_two_mul', Real.cos_two_mul', Real.cos_two_mul']
  simp only [cycle, hop]
  generalize Real.cos (q 0) = ca, Real.cos (q 1) = cb, Real.cos (q 2) = cc, Real.sin (q 0) = sa, Real.sin (q 1) = sb, Real.sin (q 2) = sc
  apply Complex.ext
  · rw [ofReal_re]; simp [ask, axes, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [ofReal_im]; simp [ask, axes, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- **10. So the order of the axes doesn't show.** How a wave is turned doesn't go by which axis comes first, nor by which way along any axis the wave goes -/
theorem the_order_does_not_show (p : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : (cycle fun a => if s a then p (e a) else -p (e a)).trace = (cycle p).trace := by
  rw [there_and_back_again, there_and_back_again]
  have c : ∀ a, Real.cos (2 * (if s a then p (e a) else -p (e a))) = Real.cos (2 * p (e a)) := fun a => by
    cases s a
    · simp only [Bool.false_eq_true, if_false]; rw [mul_neg, Real.cos_neg]
    · simp only [if_true]
  rw [Finset.prod_congr rfl fun a _ => c a, Equiv.prod_comp e fun a => Real.cos (2 * p a)]

/-- **11. In one order it does.** The wave the other way is turned otherwise, whenever it goes along all three axes -/
theorem in_one_order_it_shows (a b c : ℝ) (h : Real.sin a * Real.sin b * Real.sin c ≠ 0) :
    (hop (axes 0) (-a) * hop (axes 1) (-b) * hop (axes 2) (-c)).trace ≠ (hop (axes 0) a * hop (axes 1) b * hop (axes 2) c).trace := fun e => by
  rw [in_one_order, in_one_order, ofReal_inj] at e
  simp only [Real.cos_neg, Real.sin_neg] at e
  exact h (by linarith)

/-- **12. Where the runs of cycles there and back end.** Each axis is hopped along twice. So whole cycles have runs to the places with all three counts even, every one of them. Some of those runs carry nothing: the middle axis is asked twice running, and gives one answer -/
theorem cycles_reach (t : Fin d → ℤ) : (∃ (k : ℕ) (L : List (Fin d → Bool)), L.length = 2 * k ∧ tally (wholeSteps L) = t) ↔ ∀ a, Even (t a) := by
  constructor
  · rintro ⟨k, L, l, h⟩ a
    obtain ⟨c, hc⟩ := ((after_whole_steps L.length t).1 ⟨L, rfl, h⟩ a).2
    rw [l] at hc; exact ⟨k - c, by push_cast at hc; omega⟩
  · intro h
    obtain ⟨L, l, hL⟩ := (after_whole_steps (2 * ∑ a, (t a).natAbs) t).2 fun a => by
      have le : (t a).natAbs ≤ ∑ a, (t a).natAbs := Finset.single_le_sum (f := fun a => (t a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      obtain ⟨c, hc⟩ := h a
      refine ⟨by rw [Int.abs_eq_natAbs]; omega, ⟨((∑ a, (t a).natAbs : ℕ) : ℤ) - c, by push_cast; omega⟩⟩
    exact ⟨_, L, l, hL⟩

end Minimal
#print axioms Minimal.one_grid_or_none
#print axioms Minimal.one_difference
#print axioms Minimal.the_rule_has_to_be_the_same
#print axioms Minimal.as_the_inputs_say
#print axioms Minimal.in_one_order
#print axioms Minimal.there_and_back_again
#print axioms Minimal.the_order_does_not_show
#print axioms Minimal.in_one_order_it_shows
#print axioms Minimal.cycles_reach
