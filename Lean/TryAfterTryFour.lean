/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TryAfterTry

/-!
# How often, from the four conditions of the paper

`TryAfterTry` goes by the two sentences about two systems of `ElsewhereFromTwo`. Here the same is had from the paper's conditions (T1) to (T4), each said of how often so far: the order of the signals, a complete cycle, a place without a moment, and what is done elsewhere without loss.

* Each answer comes as often as its square (`how_often_by_the_article`).
* Conversely, where that is so, the four conditions hold (`the_other_way`).
* The clock of `TryAfterTry` keeps them as well (`the_clock_as_well`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Often
open Simple (turn val)

/-- the squares where something is left, from the one sentence on the other places in place of the two on two occupants -/
theorem the_squares_from_one {n : ℕ} {s : Runs n → Fin n → ℝ}
    (order : ∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → s x = s y) (round : ∀ (x : Runs n) i, NotAll x → x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) (one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1)
    (elsewhere : ∀ (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ x, NotAll x → s (allOf F x) c = s x c)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  classical
  let u : Runs n → Fin n → ℝ := fun x => if NotAll x then s x else shares x
  have sq := the_squares_keep_them (n := n)
  have same : ∀ x y : Runs n, (∀ i, comesTo (x i) = comesTo (y i)) → (NotAll x ↔ NotAll y) := fun x y e => by unfold NotAll; simp only [e]
  have rules : NoTrace u := by
    refine ⟨fun x y p => ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i hi => ?_, fun F c lost hc x => ?_⟩
    · have e := same x y fun i => ((p i).map val).sum_eq
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.1 k)]; exact order x y k p
      · simp only [u, if_neg k, if_neg fun h => k (e.2 h)]; exact sq.order x y p
    · have e := same (Function.update x i (x i ++ cycle)) x fun j => by
        by_cases ji : j = i
        · subst ji; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
        · rw [Function.update_of_ne ji]
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.2 k)]; exact round x i k hi
      · simp only [u, if_neg k, if_neg fun h => k (e.1 h)]; exact sq.round x i hi
    · by_cases k : NotAll x
      · simp only [u, if_pos k]; exact nothing x i k hi
      · simp only [u, if_neg k]; exact sq.nothing x i hi
    · have k : NotAll x := ⟨i, hi⟩
      simp only [u, if_pos k]; exact one x k
    · by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (still_there lost k)]; exact elsewhere F c lost hc x k
      · simp only [u, if_neg k, if_neg fun h => k (left_before lost h)]; exact sq.elsewhere F c lost hc x
  obtain ⟨i, hi⟩ := id x0
  have := rules.the_squares four x hi c
  simpa only [u, if_pos x0] using this

open Classical in
/-- how often along `V`, for every run on `n` places -/
noncomputable def sharesAlong {n : ℕ} (found : ∀ x : Runs n, NotAll x → ℕ → Fin n) (V : Ultrafilter ℕ) (x : Runs n) (c : Fin n) : ℝ := if h : NotAll x then along V (found x h) c else 0
theorem sharesAlong_is {n : ℕ} (found : ∀ x : Runs n, NotAll x → ℕ → Fin n) (V : Ultrafilter ℕ) {x : Runs n} (h : NotAll x) : sharesAlong found V x = along V (found x h) := by
  funext c; exact dif_pos h

/-- **How often, from the article's conditions (T1) to (T4),** each said of how often so far -/
theorem how_often_by_the_article {n : ℕ} (found : ∀ x : Runs n, NotAll x → ℕ → Fin n)
    (order : ∀ (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, (x i).Perm (y i)) → ∀ c, AsOften (part (found x hx) c) (part (found y hy) c))
    (round : ∀ (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] → ∀ c, AsOften (part (found _ hy) c) (part (found x hx) c))
    (nothing : ∀ (x : Runs n) (hx : NotAll x) i, x i = [] → ∀ j, found x hx j ≠ i)
    (elsewhere : ∀ (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (part (found _ hy) c) (part (found x hx) c))
    (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (part (found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  have r1 : ∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → sharesAlong found V x = sharesAlong found V y := fun x y hx p => by
    have hy : NotAll y := by obtain ⟨i, hi⟩ := hx; exact ⟨i, by rwa [show comesTo (y i) = comesTo (x i) from ((p i).map val).sum_eq.symm]⟩
    rw [sharesAlong_is found V hx, sharesAlong_is found V hy]; exact funext fun c => along_same le (order x y hx hy p c)
  have r2 : ∀ (x : Runs n) i, NotAll x → x i ≠ [] → sharesAlong found V (Function.update x i (x i ++ cycle)) = sharesAlong found V x := fun x i hx hi => by
    have hy : NotAll (Function.update x i (x i ++ cycle)) := by
      obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
      by_cases e : k = i
      · subst e; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
      · rwa [Function.update_of_ne e]
    rw [sharesAlong_is found V hx, sharesAlong_is found V hy]; exact funext fun c => along_same le (round x i hx hy hi c)
  have r3 : ∀ (x : Runs n) i, NotAll x → x i = [] → sharesAlong found V x i = 0 := fun x i hx hi => by
    rw [sharesAlong_is found V hx]; refine along_eq (tendsto_const_nhds.congr fun M => ?_)
    simp [part, far, nothing x hx i hi]
  have r4 : ∀ x : Runs n, NotAll x → ∑ o, sharesAlong found V x o = 1 := fun x hx => by rw [sharesAlong_is found V hx]; exact along_one le _
  have r5 : ∀ (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ x, NotAll x → sharesAlong found V (allOf F x) c = sharesAlong found V x c := fun F c lost hc x hx => by
    rw [sharesAlong_is found V hx, sharesAlong_is found V (still_there lost hx)]; exact along_same le (elsewhere F c lost hc x hx _)
  rw [← the_squares_from_one r1 r2 r3 r4 r5 four hx c, sharesAlong_is found V hx]; exact along_is V _ c

/-- the article's conditions, said of tries, for every number of places -/
structure ByTheArticle (W : World) : Prop where
  order : ∀ {n : ℕ} (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, (x i).Perm (y i)) → ∀ c, AsOften (part (W.found x hx) c) (part (W.found y hy) c)
  round : ∀ {n : ℕ} (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] → ∀ c, AsOften (part (W.found _ hy) c) (part (W.found x hx) c)
  nothing : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) i, x i = [] → ∀ j, W.found x hx j ≠ i
  elsewhere : ∀ {n : ℕ} (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (part (W.found _ hy) c) (part (W.found x hx) c)
theorem as_the_squares {W : World} (A : ByTheArticle W) : AsTheSquares W := fun four x hx c => how_often_by_the_article W.found A.order A.round A.nothing A.elsewhere four x hx c
/-- **the other way:** where each answer comes as often as its square, all that is said of how often holds -/
theorem the_other_way {W : World} (all : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (part (W.found x hx) c) atTop (𝓝 (shares x c))) (nothing : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) i, x i = [] → ∀ j, W.found x hx j ≠ i) : ByTheArticle W where
  order x y hx hy p c := both_to (all x hx c) (by rw [show shares x c = shares y c from congrFun (the_squares_keep_them.order x y p) c]; exact all y hy c)
  round x i hx hy hi c := both_to (all _ hy c) (by rw [show shares (Function.update x i (x i ++ cycle)) c = shares x c from congrFun (the_squares_keep_them.round x i hi) c]; exact all x hx c)
  nothing := nothing
  elsewhere F c lost hc x hx hy := both_to (all _ hy c) (by rw [show shares (allOf F x) c = shares x c from the_squares_keep_them.elsewhere F c lost hc x]; exact all x hx c)
/-- the clock keeps these too -/
theorem the_clock_as_well : ByTheArticle clock := the_other_way clock_ends a_clock_keeps_them.nothing
end Minimal.Stages.Own.Two.Often
#print axioms Minimal.Stages.Own.Two.Often.as_the_squares
#print axioms Minimal.Stages.Own.Two.Often.the_other_way
#print axioms Minimal.Stages.Own.Two.Often.the_clock_as_well
#print axioms Minimal.Stages.Own.Two.Often.how_often_by_the_article
