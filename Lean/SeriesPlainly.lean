/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TryAfterTryFour
import MarkedPlainly

/-!
**How often, in a series of repetitions, from the conditions as the article has them.**

The conditions are required of the relative frequencies in a series, and only in the limit: the two sides of each differ by something that goes to nought. That the frequencies settle is not supposed. "Nothing is lost" is judged by the signals, as in `NothingLostPlainly`.
1. From (T1) to (T4) (`series_from_four`).
2. From (T1) to (T3) with (M1) and (M2) for a second system of two strips (`series_from_marker`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Often
open Simple (turn val)
open Minimal.Stages.Own.Plain (ComesBack Raw the_squares_are_raw by_the_sums alike_sum)
variable {n : ℕ}

/-- **the weights from (T1) to (T4), each required only where something is left** -/
theorem the_squares_told {s : Runs n → Fin n → ℝ}
    (told : ∀ x y : Runs n, NotAll x → (∀ i, Plain.Alike (x i) (y i)) → s x = s y) (round : ∀ (x : Runs n) i, NotAll x → x i ≠ [] → s (Function.update x i (x i ++ cycle)) = s x)
    (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) (one : ∀ x : Runs n, NotAll x → ∑ o, s x o = 1)
    (elsewhere : ∀ (F : List (Doing n)) c, ComesBack Plain.Alike F → LeftAlone F c → ∀ x, NotAll x → s (allOf F x) c = s x c)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c := by
  classical
  let u : Runs n → Fin n → ℝ := fun x => if NotAll x then s x else shares x
  have sq := the_squares_are_raw (n := n)
  have same : ∀ x y : Runs n, (∀ i, comesTo (x i) = comesTo (y i)) → (NotAll x ↔ NotAll y) := fun x y e => by unfold NotAll; simp only [e]
  have rules : Raw Plain.Alike u := by
    refine ⟨fun x y p => ?_, fun x i hi => ?_, fun x i hi => ?_, fun x i hi => ?_, fun F c lost hc x => ?_⟩
    · have e := same x y fun i => alike_sum (p i)
      by_cases k : NotAll x
      · simp only [u, if_pos k, if_pos (e.1 k)]; exact told x y k p
      · simp only [u, if_neg k, if_neg fun h => k (e.2 h)]; exact sq.told x y p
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
      · simp only [u, if_pos k, if_pos (still_there (by_the_sums lost) k)]; exact elsewhere F c lost hc x k
      · simp only [u, if_neg k, if_neg fun h => k (left_before (by_the_sums lost) h)]; exact sq.elsewhere F c lost hc x
  obtain ⟨i, hi⟩ := id x0
  have := rules.the_squares four x hi c
  simpa only [u, if_pos x0] using this

section
variable (found : ∀ x : Runs n, NotAll x → ℕ → Fin n)
/-- (T1), (T2) and (T3), of a series -/
structure SeriesPlain : Prop where
  told : ∀ (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, Plain.Alike (x i) (y i)) → ∀ c, AsOften (part (found x hx) c) (part (found y hy) c)
  round : ∀ (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] → ∀ c, AsOften (part (found _ hy) c) (part (found x hx) c)
  nothing : ∀ (x : Runs n) (hx : NotAll x) i, x i = [] → Tendsto (part (found x hx) i) atTop (𝓝 0)
variable {found}

theorem along_plain (P : SeriesPlain found) {V : Ultrafilter ℕ} (le : (V : Filter ℕ) ≤ atTop) :
    (∀ x y : Runs n, NotAll x → (∀ i, Plain.Alike (x i) (y i)) → sharesAlong found V x = sharesAlong found V y) ∧
    (∀ (x : Runs n) i, NotAll x → x i ≠ [] → sharesAlong found V (Function.update x i (x i ++ cycle)) = sharesAlong found V x) ∧
    (∀ (x : Runs n) i, NotAll x → x i = [] → sharesAlong found V x i = 0) ∧ ∀ x : Runs n, NotAll x → ∑ o, sharesAlong found V x o = 1 := by
  refine ⟨fun x y hx p => ?_, fun x i hx hi => ?_, fun x i hx hi => ?_, fun x hx => ?_⟩
  · have hy : NotAll y := by obtain ⟨i, hi⟩ := hx; exact ⟨i, by rwa [← alike_sum (p i)]⟩
    rw [sharesAlong_is found V hx, sharesAlong_is found V hy]; exact funext fun c => along_same le (P.told x y hx hy p c)
  · have hy : NotAll (Function.update x i (x i ++ cycle)) := by
      obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
      by_cases e : k = i
      · subst e; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
      · rwa [Function.update_of_ne e]
    rw [sharesAlong_is found V hx, sharesAlong_is found V hy]; exact funext fun c => along_same le (P.round x i hx hy hi c)
  · rw [sharesAlong_is found V hx]; exact along_eq ((P.nothing x hx i hi).mono_left le)
  · rw [sharesAlong_is found V hx]; exact along_one le _

/-- **from (T1) to (T4).** Each relative frequency goes to the weight -/
theorem series_from_four (P : SeriesPlain found)
    (elsewhere : ∀ (F : List (Doing n)) c, ComesBack Plain.Alike F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (part (found _ hy) c) (part (found x hx) c))
    (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (part (found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  obtain ⟨r1, r2, r3, r4⟩ := along_plain P le
  rw [← the_squares_told r1 r2 r3 r4 (fun F c lost hc x hx => by
    rw [sharesAlong_is found V hx, sharesAlong_is found V (still_there (by_the_sums lost) hx)]; exact along_same le (elsewhere F c lost hc x hx _)) four hx c, sharesAlong_is found V hx]
  exact along_is V _ c

/-- **from (T1) to (T3) with (M1) and (M2).** `with_` is the series of the system with its marker -/
theorem series_from_marker (P : SeriesPlain found) (with_ : ∀ y : Runs (n * 2), NotAll y → ℕ → Fin (n * 2))
    (m1 : ∀ (c : Fin n) (x : Runs n) (hx : NotAll x) (hy : NotAll (noting c x)), AsOften (part (fun j => secondOf (a := n) (b := 2) (with_ _ hy j)) 1) (part (found x hx) c))
    (m2 : ∀ F : List (Doing n), ComesBack Plain.Alike F → ∀ (y : Runs (n * 2)) (hy : NotAll y) (hz : NotAll (allOf (F.map (toFirst 2)) y)) j,
      AsOften (part (fun m => secondOf (a := n) (b := 2) (with_ _ hz m)) j) (part (fun m => secondOf (a := n) (b := 2) (with_ y hy m)) j))
    (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (part (found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  obtain ⟨r1, r2, r3, r4⟩ := along_plain P le
  have at2 : ∀ (y : Runs (n * 2)) (hy : NotAll y) (j : Fin 2), atSecond (sharesAlong with_ V) y j = along V (fun m => secondOf (a := n) (b := 2) (with_ y hy m)) j := fun y hy j => by
    rw [second_along]; unfold atSecond; rw [sharesAlong_is with_ V hy]
  have key := Plainly.the_squares_plainly (s := sharesAlong found V) (t := sharesAlong with_ V)
    (fun F lost y hy j => by rw [at2 _ (still_there (first_loses_nothing (by_the_sums lost)) hy), at2 y hy]; exact along_same le (m2 F lost y hy _ j))
    (fun c x hx => by rw [at2 _ (noting_left hx), sharesAlong_is found V hx]; exact along_same le (m1 c x hx _)) r1 r2 r3 r4 four hx c
  rw [← key, sharesAlong_is found V hx]; exact along_is V _ c

/-- **the other way:** if each relative frequency goes to the weight, (T1) to (T4) hold in the limit -/
theorem back_from_the_weights (all : ∀ (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (part (found x hx) c) atTop (𝓝 (shares x c))) : SeriesPlain found ∧
    ∀ (F : List (Doing n)) c, ComesBack Plain.Alike F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (part (found _ hy) c) (part (found x hx) c) := by
  have sq := the_squares_are_raw (n := n)
  refine ⟨⟨fun x y hx hy p c => both_to (all x hx c) (by rw [sq.told x y p]; exact all y hy c), fun x i hx hy hi c => both_to (all _ hy c) (by rw [sq.round x i hi]; exact all x hx c),
    fun x hx i hi => by rw [← sq.nothing x i hi]; exact all x hx i⟩, fun F c lost hc x hx hy => both_to (all _ hy c) (by rw [sq.elsewhere F c lost hc x]; exact all x hx c)⟩
end
end Minimal.Stages.Own.Two.Often
#print axioms Minimal.Stages.Own.Two.Often.series_from_four
#print axioms Minimal.Stages.Own.Two.Often.series_from_marker
#print axioms Minimal.Stages.Own.Two.Often.back_from_the_weights
