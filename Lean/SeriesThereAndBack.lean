/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import SeriesPlainly
import WhatIsUndone
import ThreeStrips

/-!
**The conditions with a mirror passed there and back in place of the rounds.**
1. From (T1) to (T4), with a splitter passed there and back as (T2): the weights (`the_squares_by_return`). A rule that goes by the sums alone, up to a factor of two, keeps (T2) (`sums_pass`). The fourth power does (`fourth_power_passes`), and the other rule for three strips (`three_strips_pass`).
2. The same, said of a series of repetitions and only in the limit (`series_by_return`, `series_with_a_marker`), and back again (`back_to_the_conditions`). A dial keeps them all (`the_dial_keeps_them`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Back
open Simple (turn val)
open Minimal.Stages.Own.Two.Often (AsOften sharesAlong sharesAlong_is along_same along_eq along_one both_to second_along AsTheSquares clock clock_ends)
variable {n : ℕ}

/-! ## 1. Shares -/

/-- **the weights from (T1) to (T4)** -/
theorem the_squares_by_return {s : Runs n → Fin n → ℝ} (h : Found s) (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e)
    (four : 4 ≤ n) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s x c = shares x c :=
  the_squares_from h nothing (fun _ i x0 => h.a_round_leaves_nothing (by omega) de tb x0 i) four x0 c

/-- so where something is left the shares are the squares, and the squares keep the conditions in their other forms as well: rounds, single signals, and "nothing is lost" judged by the signals. Whatever was shown of shares from those forms holds from these -/
theorem in_the_other_forms {s : Runs n → Fin n → ℝ} (h : Found s) (nothing : ∀ (x : Runs n) i, NotAll x → x i = [] → s x i = 0) {d e : Fin n} (de : d ≠ e) (tb : ThereAndBack s d e) (four : 4 ≤ n) :
    ∃ q : Runs n → Fin n → ℝ, NoTrace q ∧ Plain.Raw Plain.Alike q ∧ ∀ x, NotAll x → q x = s x :=
  ⟨shares, the_squares_keep_them, Plain.the_squares_are_raw, fun _ x0 => funext fun c => (the_squares_by_return h nothing de tb four x0 c).symm⟩

/-- there and back each strip comes to twice what it came to -/
theorem twice_over (d e : Fin n) (x : Runs n) (i : Fin n) : comesTo (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x) i) = 2 * comesTo (x i) := by
  rw [comesTo_allOf, show (fun i => comesTo (allOf (splitter d e) x i)) = _ from funext (comesTo_allOf _ x)]
  simp [splitter, sums, Doing.back, one_back, I_pow_three]; linear_combination (-comesTo (x i)) * I_mul_I

/-- a rule that goes by the sums, and doesn't notice if all are doubled, keeps (T2) -/
theorem sums_pass {s : Runs n → Fin n → ℝ} (h : ∀ x y : Runs n, (∀ i, comesTo (y i) = 2 * comesTo (x i)) → s y = s x) (d e : Fin n) : ThereAndBack s d e := fun x _ => h _ _ (twice_over d e x)

theorem fourth_power_passes (d e : Fin n) : ThereAndBack (Plain.byRule fun z => normSq z ^ 2) d e := sums_pass (fun x y h => by
  funext o; unfold Plain.byRule; simp only [h, normSq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by simp)) d e

theorem three_strips_pass (d e : Fin 3) : ThereAndBack Plain.other d e := sums_pass (fun x y h => by
  have t : ∀ i, comesTo (y i) = comesTo (allOf [⟨1, fun _ => 0⟩, ⟨1, fun _ => 0⟩] x i) := fun i => by rw [h, comesTo_allOf]; simp [sums]; ring
  rw [Plain.other_by_sizes t]
  funext c
  exact Plain.three_are_not_enough.elsewhere _ c (nothing_lost (N := 4) (by norm_num) fun z => by funext i; simp [sums, Doing.back, one_back]; ring) (fun P hP => by simp at hP; subst hP; rfl) x) d e

/-! ## 2. A series -/

section
variable (found : ∀ x : Runs n, NotAll x → ℕ → Fin n)
/-- (T1), (T2) and (T3), of a series -/
structure SeriesBack (d e : Fin n) : Prop where
  order : ∀ (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, (x i).Perm (y i)) → ∀ c, AsOften (Often.part (found x hx) c) (Often.part (found y hy) c)
  back : ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x))), ∀ c, AsOften (Often.part (found _ hy) c) (Often.part (found x hx) c)
  nothing : ∀ (x : Runs n) (hx : NotAll x) i, x i = [] → Tendsto (Often.part (found x hx) i) atTop (𝓝 0)
variable {found}

theorem left_twice_over (d e : Fin n) {x : Runs n} (hx : NotAll x) : NotAll (allOf ((splitter d e).map Doing.back) (allOf (splitter d e) x)) := by
  obtain ⟨i, hi⟩ := hx; exact ⟨i, by rw [twice_over]; exact mul_ne_zero two_ne_zero hi⟩

theorem along_back {d e : Fin n} (P : SeriesBack found d e) {V : Ultrafilter ℕ} (le : (V : Filter ℕ) ≤ atTop) :
    (∀ x y : Runs n, NotAll x → (∀ i, (x i).Perm (y i)) → sharesAlong found V x = sharesAlong found V y) ∧ ThereAndBack (sharesAlong found V) d e ∧
    (∀ (x : Runs n) i, NotAll x → x i = [] → sharesAlong found V x i = 0) ∧ ∀ x : Runs n, NotAll x → ∑ o, sharesAlong found V x o = 1 := by
  refine ⟨fun x y hx p => ?_, fun x hx => ?_, fun x i hx hi => ?_, fun x hx => ?_⟩
  · have hy : NotAll y := by obtain ⟨i, hi⟩ := hx; exact ⟨i, by rwa [show comesTo (y i) = comesTo (x i) from ((p i).map val).sum_eq.symm]⟩
    rw [sharesAlong_is found V hx, sharesAlong_is found V hy]; exact funext fun c => along_same le (P.order x y hx hy p c)
  · rw [sharesAlong_is found V hx, sharesAlong_is found V (left_twice_over d e hx)]; exact funext fun c => along_same le (P.back x hx _ c)
  · rw [sharesAlong_is found V hx]; exact along_eq ((P.nothing x hx i hi).mono_left le)
  · rw [sharesAlong_is found V hx]; exact along_one le _

/-- **from (T1) to (T4).** Each relative frequency goes to the weight -/
theorem series_by_return {d e : Fin n} (de : d ≠ e) (P : SeriesBack found d e)
    (elsewhere : ∀ (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (Often.part (found _ hy) c) (Often.part (found x hx) c))
    (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (Often.part (found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  obtain ⟨r1, r2, r3, r4⟩ := along_back P le
  have h : Found (sharesAlong found V) := ⟨r1, r4, fun F c lost hc x hx => by
    rw [sharesAlong_is found V hx, sharesAlong_is found V (still_there lost hx)]; exact along_same le (elsewhere F c lost hc x hx _)⟩
  rw [← the_squares_by_return h r3 de r2 four hx c, sharesAlong_is found V hx]
  exact Often.along_is V _ c

/-- **from (T1) to (T3) with (M1) and (M2).** `with_` is the series of the system with its marker -/
theorem series_with_a_marker {d e : Fin n} (de : d ≠ e) (P : SeriesBack found d e) (with_ : ∀ y : Runs (n * 2), NotAll y → ℕ → Fin (n * 2))
    (m1 : ∀ (c : Fin n) (x : Runs n) (hx : NotAll x) (hy : NotAll (noting c x)), AsOften (Often.part (fun j => secondOf (a := n) (b := 2) (with_ _ hy j)) 1) (Often.part (found x hx) c))
    (m2 : ∀ F : List (Doing n), NothingLost F → ∀ (y : Runs (n * 2)) (hy : NotAll y) (hz : NotAll (allOf (F.map (toFirst 2)) y)) j,
      AsOften (Often.part (fun m => secondOf (a := n) (b := 2) (with_ _ hz m)) j) (Often.part (fun m => secondOf (a := n) (b := 2) (with_ y hy m)) j))
    (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (Often.part (found x hx) c) atTop (𝓝 (shares x c)) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  obtain ⟨r1, r2, r3, r4⟩ := along_back P le
  have at2 : ∀ (y : Runs (n * 2)) (hy : NotAll y) (j : Fin 2), atSecond (sharesAlong with_ V) y j = Often.along V (fun m => secondOf (a := n) (b := 2) (with_ y hy m)) j := fun y hy j => by
    rw [second_along]; unfold atSecond; rw [sharesAlong_is with_ V hy]
  have key := the_squares_there_and_back (s := sharesAlong found V) (t := sharesAlong with_ V)
    (fun F lost y hy j => by rw [at2 _ (still_there (first_loses_nothing lost) hy), at2 y hy]; exact along_same le (m2 F lost y hy _ j))
    (fun c x hx => by rw [at2 _ (noting_left hx), sharesAlong_is found V hx]; exact along_same le (m1 c x hx _)) r1 r3 r4 de r2 four hx c
  rw [← key, sharesAlong_is found V hx]; exact Often.along_is V _ c

/-- **the other way:** if each relative frequency goes to the weight, (T1) to (T4) hold in the limit -/
theorem back_to_the_conditions (all : ∀ (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (Often.part (found x hx) c) atTop (𝓝 (shares x c))) (d e : Fin n) : SeriesBack found d e ∧
    ∀ (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (Often.part (found _ hy) c) (Often.part (found x hx) c) :=
  ⟨⟨fun x y hx hy p c => both_to (all x hx c) (by rw [show shares x c = shares y c from congrFun (the_squares_keep_them.order x y p) c]; exact all y hy c),
    fun x hx hy c => both_to (all _ hy c) (by rw [show shares _ c = shares x c from congrFun (the_squares_pass d e x hx) c]; exact all x hx c),
    fun x hx i hi => by rw [← the_squares_keep_them.nothing x i hi]; exact all x hx i⟩,
   fun F c lost hc x hx hy => both_to (all _ hy c) (by rw [show shares (allOf F x) c = shares x c from the_squares_keep_them.elsewhere F c lost hc x]; exact all x hx c)⟩
end

/-- **said of all systems at once,** as the theorem on words needs it -/
theorem as_the_squares_by_return {W : Often.World} (P : ∀ n, 4 ≤ n → ∃ d e : Fin n, d ≠ e ∧ SeriesBack (fun x hx => W.found x hx) d e)
    (elsewhere : ∀ {n : ℕ} (F : List (Doing n)) c, NothingLost F → LeftAlone F c → ∀ (x : Runs n) (hx : NotAll x) (hy : NotAll (allOf F x)), AsOften (Often.part (W.found _ hy) c) (Often.part (W.found x hx) c)) : AsTheSquares W :=
  fun {n} four x hx c => by obtain ⟨d, e, de, Q⟩ := P n four; exact series_by_return de Q (fun F c l h x hx hy => elsewhere F c l h x hx hy) four x hx c

/-- a dial of as many parts as the squares keeps the conditions, for all systems -/
theorem the_dial_keeps_them (d e : Fin n) : SeriesBack (fun x hx => clock.found x hx) d e := (back_to_the_conditions (found := fun x hx => clock.found x hx) (fun x hx c => clock_ends x hx c) d e).1

end Minimal.Stages.Own.Two.Back
#print axioms Minimal.Stages.Own.Two.Back.the_squares_by_return
#print axioms Minimal.Stages.Own.Two.Back.in_the_other_forms
#print axioms Minimal.Stages.Own.Two.Back.fourth_power_passes
#print axioms Minimal.Stages.Own.Two.Back.three_strips_pass
#print axioms Minimal.Stages.Own.Two.Back.series_by_return
#print axioms Minimal.Stages.Own.Two.Back.series_with_a_marker
#print axioms Minimal.Stages.Own.Two.Back.back_to_the_conditions
#print axioms Minimal.Stages.Own.Two.Back.as_the_squares_by_return
#print axioms Minimal.Stages.Own.Two.Back.the_dial_keeps_them
