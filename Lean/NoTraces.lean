/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import BothNearly
import ThreeStrips
import NothingLostPlainly

/-!
**What it means that a run leaves no trace, and what follows.**
How often it's found at each strip is a share for each run, for any number of strips, and only where not everything cancels. `NoTrace` says four things of the shares:
1. they're counted among the times that it's found somewhere (`one`);
2. it's the same run however its strips are called, and however many more there are where it hasn't been (`same`);
3. a strip that has been there and goes round once more isn't noticed (`round`);
4. what is done among the other strips isn't noticed at this one (`elsewhere`).
Nothing is said of the order of the moments, of which two sides came together, of a half-silvered mirror, of taking note, or of a strip where it hasn't been.
Then the shares are the squares, for any number of strips (`NoTrace.the_squares`), and all of these are results. What's done to one of two leaves no trace at the other (`NoTrace.apart`), and that sentence can be put in the place of the fourth (`the_other_way`).
None of the four can be left out (`none_left_out`).
The proof. With the totals held, a share is so much for the square and so much for each moment (`Free.everywhere`). A pair that cancels isn't noticed at a strip that has been there: with the same pair a step on it makes a round. So a moment counts for nothing by itself.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Traces
open Simple (turn val)
open Minimal.Stages.Own.Two.Order Minimal.Stages.Own.Two.Drift
open Minimal.Stages.Own.Two.Nearly (SameRun share_of)
open Minimal.Stages.Own.Two.Back (partly partly_found a_part_only)
open Minimal.Stages.Own.Plain (byRule any_rule_keeps_the_rest)
variable {n : ℕ}

/-! ## 1. The four, and the sentence about two -/

/-- counted among the times that it's found -/
def One (s : ∀ n, Runs n → Fin n → ℝ) : Prop := ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1
/-- a round more isn't noticed, where it has been -/
def ARound (s : ∀ n, Runs n → Fin n → ℝ) : Prop := ∀ n (y : Runs n) i, NotAll y → y i ≠ [] → s n (Function.update y i (y i ++ cycle)) = s n y
/-- what is done among the others isn't noticed at this one -/
def Elsewhere (s : ∀ n, Runs n → Fin n → ℝ) : Prop := ∀ n F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → s n (allOf F x) c = s n x c
/-- what's done to one of two isn't noticed at the other, if the other has two strips -/
def Apart (s : ∀ n, Runs n → Fin n → ℝ) : Prop := ∀ n, ApartW (a := n) (b := 2) (s (n * 2))

/-- **the run leaves no trace,** as far as how often it's found at each strip can tell -/
structure NoTrace (s : ∀ n, Runs n → Fin n → ℝ) : Prop where
  one : One s
  same : SameRun s
  round : ARound s
  elsewhere : Elsewhere s

/-! ## 2. Never where it hasn't been -/

theorem nothing_there {s : ∀ n, Runs n → Fin n → ℝ} (one : One s) (same : SameRun s) {x : Runs n} (x0 : NotAll x) {i : Fin n} (e : x i = []) : s n x i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  let y : Runs m := fun j => x (i.succAbove j)
  have xy : among (Fin.succAboveEmb i) y = x := by
    funext k
    by_cases ki : k = i
    · subst ki; rw [e]; exact among_not _ _ fun ⟨a, ha⟩ => Fin.succAbove_ne k a ha
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ki; exact among_at (Fin.succAboveEmb i) y j
  have y0 : NotAll y := by
    obtain ⟨k, hk⟩ := x0
    have ki : k ≠ i := fun q => hk (by rw [q, e]; simp [comesTo])
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ki; exact ⟨j, hk⟩
  have a := one _ x x0
  rw [Fin.sum_univ_succAbove _ i] at a
  have b : ∀ j, s (m + 1) x (i.succAbove j) = s m y j := fun j => by
    have := same (Fin.succAboveEmb i) y y0 j; rw [xy] at this; exact this
  simp only [b, one m y y0] at a; linarith

theorem wide_is (m : ℕ) (x : Runs n) : among (Fin.castAddEmb m) x = Drift.wide m x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [wide_at]; exact among_at (Fin.castAddEmb m) x i
  · rw [wide_new]; exact among_not _ _ fun ⟨a, ha⟩ => by
      have := congrArg Fin.val ha; simp at this; have := a.isLt; omega

theorem free {s : ∀ n, Runs n → Fin n → ℝ} (one : One s) (same : SameRun s) (elsewhere : Elsewhere s) : Free s :=
  ⟨one, fun _ _ _ x0 e => nothing_there one same x0 e, elsewhere, fun n m x x0 c => by rw [← wide_is]; exact same (Fin.castAddEmb m) x x0 c⟩

namespace NoTrace
variable {s : ∀ n, Runs n → Fin n → ℝ} (h : NoTrace s)
include h

theorem plain : Plain s := ⟨h.one, h.elsewhere, fun n m _ => ⟨n + m, Fin.castAddEmb m, le_rfl, h.same _⟩⟩
/-- it is never found at a strip where it has not been -/
theorem not_there {x : Runs n} (x0 : NotAll x) {i : Fin n} (e : x i = []) : s n x i = 0 := nothing_there h.one h.same x0 e

/-- the order of the moments isn't noticed -/
theorem the_order {x y : Runs n} (x0 : NotAll x) (p : ∀ i, (x i).Perm (y i)) : s n x = s n y := h.plain.the_order_is_nothing x0 p
/-- nor which two sides came together -/
theorem the_pairs {x y : Runs n} (x0 : NotAll x) (p : ∀ i, ((x i).map Prod.fst).Perm ((y i).map Prod.fst)) (q : ∀ i, ((x i).map Prod.snd).Perm ((y i).map Prod.snd)) : s n x = s n y :=
  h.plain.the_two_sides_are_nothing x0 p q

/-! ## 3. A pair that cancels isn't noticed -/

omit h in
/-- every strip stays, and every strip goes a step on: with a pair that cancels it's a round -/
theorem step_lossless : NothingLost ([⟨1, fun _ => 0⟩, ⟨1, fun _ => 1⟩] : List (Doing n)) := nothing_lost (N := 2) (by norm_num) fun z => by
  funext i; simp [sums, Doing.back, one_back, I_pow_three]; linear_combination (-z i) * I_mul_I

/-- **a pair that cancels isn't noticed at a strip that has been there** -/
theorem a_pair {x : Runs n} (x0 : NotAll x) {a : Fin n} (xa : x a ≠ []) : s n (Function.update x a (x a ++ pair)) = s n x := by
  let P : List (Doing n) := [⟨1, fun _ => 0⟩, ⟨1, fun _ => 1⟩]
  have at' : ∀ (z : Runs n) i, allOf P z i = z i ++ (z i).map turn := fun z i => by simp [P, allOf]
  have stay : ∀ c, LeftAlone P c := fun c Q hQ => by simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hQ; rcases hQ with rfl | rfl <;> rfl
  have cp : comesTo pair = 0 := amt_zero.1 amt_pair
  have y0 : NotAll (Function.update x a (x a ++ pair)) := by
    obtain ⟨i, hi⟩ := x0; refine ⟨i, ?_⟩
    by_cases ia : i = a
    · subst ia; rwa [Function.update_self, comesTo_two, cp, add_zero]
    · rwa [Function.update_of_ne ia]
  have Px := still_there step_lossless x0
  have on : ∀ z : Runs n, NotAll z → s n (allOf P z) = s n z := fun z z0 => funext fun c => h.elsewhere n P c step_lossless (stay c) z z0
  rw [← on _ y0, ← on _ x0, ← h.round n (allOf P x) a Px (by rw [at']; simp [xa])]
  refine h.plain.by_sum_and_number (still_there step_lossless y0) fun i => ?_
  by_cases ia : i = a
  · subst ia
    rw [Function.update_self, at', at', Function.update_self]
    refine ⟨?_, by simp only [List.length_append, List.length_map, cycle, pair, List.length_cons, List.length_nil]; omega⟩
    have ct : comesTo (pair.map turn) = 0 := by simp [pair, comesTo, val, turn, away]; ring
    rw [comesTo_two, comesTo_two, comesTo_two, comesTo_cycle, List.map_append, comesTo_two, comesTo_two, cp, ct]; ring
  · rw [Function.update_of_ne ia, at', at', Function.update_of_ne ia]; exact ⟨rfl, rfl⟩

/-! ## 4. The squares -/

/-- where two strips at least come to something, and each strip has its square in moments, and pairs besides -/
theorem two_live {x : Runs n} (long : ∀ i, ∃ p, (x i).length = amt (x i) + 2 * p) {a b : Fin n} (ab : a ≠ b) (ha : comesTo (x a) ≠ 0) (hb : comesTo (x b) ≠ 0) (c : Fin n) : s n x c = shares x c := by
  classical
  have x0 : NotAll x := ⟨a, ha⟩
  have ne : ∀ {i}, comesTo (x i) ≠ 0 → x i ≠ [] := fun hi e => hi (by rw [e]; simp [comesTo])
  have cp : comesTo pair = 0 := amt_zero.1 amt_pair
  let y : Fin n → Runs n := fun d => Function.update x d (x d ++ pair)
  have ya : ∀ d i, amt (y d i) = amt (x i) := fun d i => by
    have : comesTo (y d i) = comesTo (x i) := by
      by_cases e : i = d
      · subst e; simp only [y, Function.update_self]; rw [comesTo_two, cp, add_zero]
      · simp only [y, Function.update_of_ne e]
    have := amt_is (y d i); rw [‹comesTo (y d i) = _›, amt_is] at this; exact_mod_cast (mul_left_cancel₀ two_ne_zero this).symm
  have yl : ∀ d i, (y d i).length = (x i).length + if i = d then 2 else 0 := fun d i => by
    by_cases e : i = d
    · subst e; simp only [y, Function.update_self, List.length_append, if_true]; rfl
    · simp only [y, Function.update_of_ne e, if_neg e, add_zero]
  have live : ∀ d i, comesTo (x i) ≠ 0 → comesTo (y d i) ≠ 0 := fun d i hi e => hi (amt_zero.1 (by rw [← ya d]; exact amt_zero.2 e))
  obtain ⟨α, β, all⟩ := (free h.one h.same h.elsewhere).everywhere n (∑ i, amt (x i)) (∑ i, (x i).length + 2)
  have f : ∀ d c, s n (y d) c = α * amt (x c) + β * (y d c).length := fun d c => by
    rw [← ya d c]
    exact all n le_rfl (y d) (by simp only [ya]) (by simp only [yl]; rw [Finset.sum_add_distrib]; simp) (fun i => by
      obtain ⟨p, hp⟩ := long i
      rw [ya, yl, hp]; split_ifs
      · exact ⟨p + 1, by ring⟩
      · exact ⟨p, by ring⟩) ⟨a, b, ab, live d a ha, live d b hb⟩ c
  have fa := f a a; have fb := f b a
  rw [h.a_pair x0 (ne ha), yl, if_pos rfl] at fa
  rw [h.a_pair x0 (ne hb), yl, if_neg ab] at fb
  have β0 : β = 0 := by push_cast at fa fb; linarith
  have fc : ∀ c, s n x c = α * amt (x c) := fun c => by have := f a c; rwa [h.a_pair x0 (ne ha), β0, zero_mul, add_zero] at this
  have o := h.one n x x0
  simp only [fc] at o; rw [← Finset.mul_sum, ← Nat.cast_sum] at o
  have A0 : ((∑ i, amt (x i) : ℕ) : ℝ) ≠ 0 := fun e => by rw [e, mul_zero] at o; exact zero_ne_one o
  rw [fc, share_of, eq_div_iff A0]; linear_combination (amt (x c) : ℝ) * o

theorem two_live' {x : Runs n} {a b : Fin n} (ab : a ≠ b) (ha : comesTo (x a) ≠ 0) (hb : comesTo (x b) ≠ 0) (c : Fin n) : s n x c = shares x c := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, amt (x i) := ⟨_, rfl⟩
  have x0 : NotAll x := ⟨a, ha⟩
  have lost := swell_lossless (n := n) (a := 2) (j := 2 * A + 1) (by norm_num)
  have stay : ∀ c, LeftAlone (swell n 2 (2 * A + 1)) c := fun c P hP => by rw [swell_stays P hP]; rfl
  have live : ∀ i, comesTo (x i) ≠ 0 → comesTo (allOf (swell n 2 (2 * A + 1)) x i) ≠ 0 := fun i hi e => by
    have := amt_zero.2 e; rw [swell_amt] at this; exact hi (amt_zero.1 (by omega))
  rw [← h.elsewhere n _ c lost (stay c) x x0, ← Back.squares_found.elsewhere _ c lost (stay c) x x0]
  refine h.two_live (fun i => ?_) ab (live a ha) (live b hb) c
  rw [swell_amt, swell_long]
  rcases Nat.eq_zero_or_pos (x i).length with e | e
  · exact ⟨0, by rw [List.length_eq_zero_iff.1 e, amt_nil]; simp⟩
  · have le : amt (x i) ≤ A := by rw [hA]; exact Finset.single_le_sum (f := fun i => amt (x i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have m : A ≤ A * (x i).length := Nat.le_mul_of_pos_right A e
    refine ⟨2 * (A * (x i).length) + 2 * (x i).length - 2 * amt (x i), ?_⟩
    have : (2 + 2 * (2 * A + 1)) * (x i).length = 4 * (A * (x i).length) + 4 * (x i).length := by ring
    rw [this]; omega

/-- **the squares, for any number of strips** -/
theorem the_squares {x : Runs n} (x0 : NotAll x) (c : Fin n) : s n x c = shares x c := by
  classical
  by_cases two' : ∃ a b, a ≠ b ∧ comesTo (x a) ≠ 0 ∧ comesTo (x b) ≠ 0
  · obtain ⟨a, b, ab, ha, hb⟩ := two'; exact h.two_live' ab ha hb c
  obtain ⟨k, hk⟩ := id x0
  have dead : ∀ d, d ≠ k → comesTo (x d) = 0 := fun d dk => by_contra fun e => two' ⟨d, k, dk, e, hk⟩
  -- one strip only comes to something: a new strip is brought in, and a mirror between the two
  have none' : ∀ d, d ≠ k → s n x d = 0 := fun d dk => by
    let k' : Fin (n + 1) := Fin.castAdd 1 k
    let e' : Fin (n + 1) := Fin.natAdd n 0
    have ke : k' ≠ e' := fun q => by have := congrArg Fin.val q; simp [k', e'] at this; have := k.isLt; omega
    have de : Fin.castAdd 1 d ≠ e' := fun q => by have := congrArg Fin.val q; simp [e'] at this; have := d.isLt; omega
    have dk' : Fin.castAdd 1 d ≠ k' := fun q => dk (Fin.castAdd_injective n 1 q)
    have lost := Back.splitter_lossless k' e'
    have stay : LeftAlone (Back.splitter k' e') (Fin.castAdd 1 d) := fun P hP => by
      simp only [Back.splitter, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne dk' de
    have sp : ∀ i, comesTo (allOf (Back.splitter k' e') (Drift.wide 1 x) i) = comesTo (Drift.wide 1 x i) + I * comesTo (Drift.wide 1 x (Equiv.swap k' e' i)) := fun i => by
      rw [comesTo_allOf]; simp [sums, Back.splitter]
    have new : comesTo (Drift.wide 1 x e') = 0 := by rw [wide_new]; simp [comesTo]
    have old : comesTo (Drift.wide 1 x k') ≠ 0 := by rw [wide_at]; exact hk
    rw [← (free h.one h.same h.elsewhere).wider n 1 x x0 d, ← h.elsewhere _ _ _ lost stay _ (wide_left 1 x0),
      h.two_live' ke (by rw [sp, Equiv.swap_apply_left, new, mul_zero, add_zero]; exact old) (by rw [sp, Equiv.swap_apply_right, new, zero_add]; exact mul_ne_zero I_ne_zero old)]
    unfold shares
    rw [sp, Equiv.swap_apply_of_ne_of_ne dk' de, wide_at, dead d dk]; simp
  have sq : ∀ d, d ≠ k → shares x d = 0 := fun d dk => by unfold shares; rw [dead d dk]; simp
  by_cases ck : c = k
  · subst ck
    have a := h.one n x x0; have b := Back.squares_found.one x x0
    rw [Finset.sum_eq_single c (fun d _ dc => none' d dc) (by simp)] at a
    rw [Finset.sum_eq_single c (fun d _ dc => sq d dc) (by simp)] at b
    rw [a, b]
  · rw [none' c ck, sq c ck]

theorem are_the_squares {x : Runs n} (x0 : NotAll x) : s n x = shares x := funext fun c => h.the_squares x0 c

/-! ## 5. What else follows -/

/-- **only what the moments come to counts** -/
theorem only_the_sums {x y : Runs n} (x0 : NotAll x) (same : ∀ i, comesTo (x i) = comesTo (y i)) : s n x = s n y := by
  have y0 : NotAll y := by obtain ⟨i, hi⟩ := x0; exact ⟨i, by rwa [← same i]⟩
  rw [h.are_the_squares x0, h.are_the_squares y0]; funext c; simp only [shares, same]

/-- **a half-silvered mirror passed there and back is as if it hadn't been passed,** whichever two strips it's between -/
theorem the_mirror (d e : Fin n) : Back.ThereAndBack (s n) d e := fun x x0 => by
  rw [h.are_the_squares x0, h.are_the_squares (still_there (nothing_lost (N := 2) (by norm_num) fun z => by
    funext i; simp [Back.splitter, sums, Doing.back, one_back, I_pow_three]; linear_combination (-z i) * I_mul_I) (still_there (Back.splitter_lossless d e) x0))]
  exact Back.the_squares_pass d e x x0

/-- **what's done to one of two leaves no trace at the other** -/
theorem apart : Apart s := fun n F lost y y0 j => by
  have a : ∀ y : Runs (n * 2), NotAll y → atSecond (a := n) (b := 2) (s (n * 2)) y j = atSecond (a := n) (b := 2) shares y j := fun y y0 => Finset.sum_congr rfl fun i _ => h.the_squares y0 _
  rw [a _ (still_there (first_loses_nothing lost) y0), a y y0]; exact the_squares_have_both.1 F lost y j

/-- and so for two of any sizes: how often the second is found at each of its strips doesn't show what is done to the first -/
theorem apart_any {a b : ℕ} {F : List (Doing a)} (lost : NothingLost F) {y : Runs (a * b)} (y0 : NotAll y) (j : Fin b) : atSecond (s (a * b)) (allOf (F.map (toFirst b)) y) j = atSecond (s (a * b)) y j := by
  have e : ∀ y : Runs (a * b), NotAll y → atSecond (s (a * b)) y j = sizeAt y j / ∑ j, sizeAt y j := fun y y0 => by
    have : atSecond (s (a * b)) y j = atSecond shares y j := Finset.sum_congr rfl fun i _ => h.the_squares y0 _
    rw [this]; unfold atSecond shares; rw [← Finset.sum_div]; congr 1; exact in_all_sizes y
  obtain ⟨N, N0, hN⟩ := id lost
  rw [e _ (still_there (first_loses_nothing lost) y0), e y y0]; simp only [size_done hN, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by exact_mod_cast N0.ne')

/-- **taking note of whether it's at `c` doesn't change how often it's found there** -/
theorem noted : ∀ n, NotedW (s n) (s (n * 2)) := fun n c x x0 => by
  rw [h.the_squares x0 c, ← the_squares_have_both.2 c x]
  exact Finset.sum_congr rfl fun i _ => h.the_squares (noting_left x0) _
end NoTrace

/-- **the squares leave no trace** -/
theorem the_squares_leave_none : NoTrace fun n => shares (n := n) := by
  refine ⟨fun n x x0 => Back.squares_found.one x x0, fun {n N} e x x0 c => ?_, fun n y i _ _ => ?_, fun n F c lost hc x x0 => Back.squares_found.elsewhere F c lost hc x x0⟩
  · unfold shares; rw [among_at]; congr 1
    have : ∑ i ∈ Finset.univ.map e, normSq (comesTo (among e x i)) = ∑ i, normSq (comesTo (among e x i)) := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [among_not e x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]; simp [comesTo]
    rw [← this, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ => by rw [among_at]
  · have : ∀ j, comesTo (Function.update y i (y i ++ cycle) j) = comesTo (y j) := fun j => by
      by_cases ji : j = i
      · subst ji; simp [comesTo_two, comesTo_cycle]
      · rw [Function.update_of_ne ji]
    funext o; simp only [shares, this]

/-! ## 6. The sentence about two, in the place of the fourth -/

/-- where the moments of each strip are set down when a second system takes note of whether the first is at `c` -/
def named (c : Fin n) : Fin n ↪ Fin (n * 2) := ⟨fun i => two i (noteOf c i), fun a b q => by simpa using congrArg (firstOf (a := n) (b := 2)) q⟩
/-- **a note is a name:** the run with the note is the run itself, set down at other strips -/
theorem a_note_is_a_name (c : Fin n) (x : Runs n) : noting c x = among (named c) x := by
  funext z
  obtain ⟨i, j, rfl⟩ : ∃ i j, z = two (a := n) (b := 2) i j := ⟨_, _, (two_of z).symm⟩
  by_cases e : j = noteOf c i
  · subst e
    have := among_at (named c) x i
    rw [show named c i = two i (noteOf c i) from rfl] at this
    rw [this]; simp [noting]
  · rw [among_not _ _ fun ⟨a, ha⟩ => e (by
      have ha : two (a := n) (b := 2) a (noteOf c a) = two i j := ha
      have h1 : a = i := by simpa using congrArg (firstOf (a := n) (b := 2)) ha
      have h2 : noteOf c a = j := by simpa using congrArg (secondOf (a := n) (b := 2)) ha
      rw [← h2, h1])]
    simp [noting, e]

/-- **so taking note of whether it's at `c` doesn't change how often it's found there:** the names alone say so -/
theorem noted_by_name {s : ∀ n, Runs n → Fin n → ℝ} (one : One s) (same : SameRun s) : ∀ n, NotedW (s n) (s (n * 2)) := fun n c x x0 => by
  have w : ∀ i, noteOf c i = if i = c then 1 else 0 := fun i => by by_cases e : i = c <;> simp [noteOf, e]
  unfold atSecond
  rw [Finset.sum_eq_single c (fun i _ ic => nothing_there one same (noting_left x0) (by simp [noting, noteOf, ic])) (by simp)]
  have := same (named c) x x0 c
  rwa [← a_note_is_a_name, show named c c = two c 1 by simp [named, noteOf]] at this

/-- **It comes to the same** whether the fourth is said of the strips of one system, or of two systems: what's done to one of them leaves no trace at the other -/
theorem the_other_way (s : ∀ n, Runs n → Fin n → ℝ) : NoTrace s ↔ One s ∧ SameRun s ∧ ARound s ∧ Apart s :=
  ⟨fun h => ⟨h.one, h.same, h.round, h.apart⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun n F k lost hk _ x0 => elsewhere_where_left (d n) (noted_by_name a b n) F k lost hk x0⟩⟩

/-! ## 7. Without the round one number is open, and any number will do -/

theorem balls_apart : Apart fun n => balls (n := n) := fun n F lost y y0 j => by
  have at2 : ∀ (y : Runs (n * 2)) (j : Fin 2), atSecond (a := n) (b := 2) balls y j = ((∑ i, (y (two i j)).length : ℕ) : ℝ) / ((∑ s, (y s).length : ℕ) : ℝ) := fun y j => by
    unfold atSecond balls; rw [← Finset.sum_div]; push_cast; rfl
  have L0 : F.length ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := still_there (first_loses_nothing (b := 2) lost) y0
    rw [List.length_eq_zero_iff.1 e] at hi; exact hi (by simp [allOf, comesTo])
  have col : ∑ i, (allOf (F.map (toFirst 2)) y (two i j)).length = F.length * ∑ i, (y (two i j)).length := by
    simp only [first_does]; exact as_many F (column y j)
  rw [at2, at2, col, as_many, List.length_map]; push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast L0)
theorem balls_same : SameRun fun n => balls (n := n) := fun {n N} e x _ c => by
  have : ∑ i ∈ Finset.univ.map e, (among e x i).length = ∑ i, (among e x i).length := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [among_not e x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]; rfl
  show ((among e x (e c)).length : ℝ) / ((∑ i, (among e x i).length : ℕ) : ℝ) = (x c).length / ((∑ i, (x i).length : ℕ) : ℝ)
  rw [among_at, ← this, Finset.sum_map]; simp only [among_at]

/-- **every number keeps all but the round,** and the sentence about two as well -/
theorem each_number (u : ℝ) : One (fun n => partly (n := n) u) ∧ SameRun (fun n => partly (n := n) u) ∧ Elsewhere (fun n => partly (n := n) u) ∧ Apart (fun n => partly (n := n) u) := by
  have q := the_squares_leave_none
  refine ⟨fun n x x0 => (partly_found u).1.one x x0, fun {n N} e x x0 c => ?_, fun n F c lost hc x x0 => (partly_found u).1.elsewhere F c lost hc x x0, fun n F lost y y0 j => ?_⟩
  · have a := q.same e x x0 c; have b := balls_same e x x0 c
    simp only at a b; simp only [partly]; rw [a, b]
  · have sp : ∀ y : Runs (n * 2), atSecond (a := n) (b := 2) (partly u) y j = (1 - u) * atSecond (a := n) (b := 2) balls y j + u * atSecond (a := n) (b := 2) shares y j := fun y => by
      simp only [partly, atSecond, Finset.sum_add_distrib, Finset.mul_sum]
    have b := balls_apart n F lost y y0 j; have c := q.apart n F lost y y0 j
    simp only at b c; simp only [sp]; rw [b, c]

/-- strip 0 has two equal moments, strip 1 has one, and strip 2 none -/
def twoOne : Runs 3 := ![[(true, true), (true, true)], [(true, true)], []]
theorem twoOne_left : NotAll twoOne := ⟨1, by simp [twoOne, comesTo, val, Complex.ext_iff]⟩
theorem twoOne_first : shares twoOne 0 = 4 / 5 := Plain.once_and_twice.2

/-! ## 8. None of the four can be left out -/

/-- **none of the four follows from the other three.** Half the squares: it isn't found every time. For three strips the rule of `ThreeStrips`, and for any other number the squares: a strip more changes the shares. By the number of moments: a round more is noticed. By fourth powers: what is done among the others is noticed. -/
theorem none_left_out :
    (∃ s : ∀ n, Runs n → Fin n → ℝ, ¬ One s ∧ SameRun s ∧ ARound s ∧ Elsewhere s) ∧ (∃ s : ∀ n, Runs n → Fin n → ℝ, One s ∧ ¬ SameRun s ∧ ARound s ∧ Elsewhere s) ∧
    (∃ s : ∀ n, Runs n → Fin n → ℝ, One s ∧ SameRun s ∧ ¬ ARound s ∧ Elsewhere s) ∧ (∃ s : ∀ n, Runs n → Fin n → ℝ, One s ∧ SameRun s ∧ ARound s ∧ ¬ Elsewhere s) := by
  classical
  have q := the_squares_leave_none
  refine ⟨⟨fun n x c => shares x c / 2, fun h => ?_, fun e x x0 c => congrArg (· / 2) (q.same e x x0 c), fun n y i y0 hi => funext fun c => congrArg (· / 2) (congrFun (q.round n y i y0 hi) c), fun n F c lost hc x x0 => congrArg (· / 2) (q.elsewhere n F c lost hc x x0)⟩, ?_, ?_, ?_⟩
  · have := h 3 twoOne twoOne_left; rw [← Finset.sum_div, q.one 3 twoOne twoOne_left] at this; norm_num at this
  · let s : ∀ n, Runs n → Fin n → ℝ := fun n => if h : n = 3 then h ▸ Plain.other else shares
    have s3 : s 3 = Plain.other := by simp [s]
    have so : ∀ n, n ≠ 3 → s n = shares := fun n h => by simp [s, h]
    have t := Plain.three_are_not_enough
    have a1 : One s := fun n x x0 => by
      by_cases h : n = 3
      · subst h; rw [s3]; obtain ⟨i, hi⟩ := x0; exact t.one x i hi
      · rw [so n h]; exact q.one n x x0
    have a3 : ARound s := fun n y i y0 hi => by
      by_cases h : n = 3
      · subst h; rw [s3]; exact t.round y i hi
      · rw [so n h]; exact q.round n y i y0 hi
    have a4 : Elsewhere s := fun n F c lost hc x x0 => by
      by_cases h : n = 3
      · subst h; rw [s3]; exact t.elsewhere F c lost hc x
      · rw [so n h]; exact q.elsewhere n F c lost hc x x0
    refine ⟨s, a1, fun a2 => ?_, a3, a4⟩
    have := (NoTrace.mk a1 a2 a3 a4).the_squares twoOne_left 0
    rw [s3, twoOne_first, show Plain.other twoOne 0 = 0 from congrFun Plain.once_and_twice.1 0] at this; norm_num at this
  · obtain ⟨b1, b2, b3, _⟩ := each_number 0
    refine ⟨_, b1, b2, fun r => ?_, b3⟩
    have := (NoTrace.mk b1 b2 r b3).the_squares twoOne_left 0
    rw [twoOne_first] at this; simp [partly, balls, twoOne, Fin.sum_univ_three] at this; norm_num at this
  · have r := fun n => any_rule_keeps_the_rest (n := n) (fun z => normSq z ^ 2) (by simp) fun z hz => pow_pos (normSq_pos.2 hz) 2
    have a1 : One fun n => byRule (n := n) fun z => normSq z ^ 2 := fun n x ⟨i, hi⟩ => (r n).2.2.2 x i hi
    have a2 : SameRun fun n => byRule (n := n) fun z => normSq z ^ 2 := fun {n N} e x _ c => by
      simp only [byRule]; rw [among_at]; congr 1
      have : ∑ i ∈ Finset.univ.map e, normSq (comesTo (among e x i)) ^ 2 = ∑ i, normSq (comesTo (among e x i)) ^ 2 := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [among_not e x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]; simp [comesTo]
      rw [← this, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ => by rw [among_at]
    have a3 : ARound fun n => byRule (n := n) fun z => normSq z ^ 2 := fun n y i _ hi => (r n).2.1 y i hi
    refine ⟨_, a1, a2, a3, fun a4 => ?_⟩
    have := (NoTrace.mk a1 a2 a3 a4).the_squares twoOne_left 0
    rw [twoOne_first] at this; simp [byRule, twoOne, comesTo, val, normSq_apply, Fin.sum_univ_three] at this; norm_num at this

/-! ## 9. One experiment -/

/-- **One number, one experiment.** Say nothing of the round, and let what's done to one of two leave no trace at the other. Then the shares of all runs go by one number `u`, and a single moment that has passed one half-silvered mirror there and back shows which it is -/
theorem one_number_and_one_experiment {s : ∀ n, Runs n → Fin n → ℝ} (one : One s) (same : SameRun s) (apart : Apart s) :
    ∃ u : ℝ, (∀ n (x : Runs n), NotAll x → s n x = partly u x) ∧ (∀ m (d e : Fin m), d ≠ e → s m (Nearly.thereAndBack d e) d = (1 + u) / 2) ∧
      ∀ n (x : Runs n), NotAll x → ∀ m (d e : Fin m), d ≠ e → ∀ c, |s n x c - shares x c| ≤ 2 * |1 - s m (Nearly.thereAndBack d e) d| := by
  have el : Elsewhere s := fun n F k lost hk _ x0 => elsewhere_where_left (apart n) (noted_by_name one same n) F k lost hk x0
  have o := fun {n : ℕ} {x : Runs n} (x0 : NotAll x) c => one_number (free one same el) apart (noted_by_name one same) x0 c
  refine ⟨_, fun n x x0 => funext fun c => o x0 c, fun m d e de => ?_, fun n x x0 m d e de c => ?_⟩
  · rw [o (Nearly.back_left d e) d, (a_part_only de _).1]
  · have := (Nearly.exactly one same apart).both_nearly de x0 c
    simpa using this
/-- and it can be any number: see `each_number` -/
theorem if_every_time {s : ∀ n, Runs n → Fin n → ℝ} (one : One s) (same : SameRun s) (apart : Apart s) {m : ℕ} {d e : Fin m} (de : d ≠ e) (out : s m (Nearly.thereAndBack d e) d = 1) : NoTrace s := by
  have sq : ∀ {n : ℕ} {x : Runs n}, NotAll x → s n x = shares x := fun x0 => funext fun c => Nearly.settled_by_one one same apart de out x0 c
  refine (the_other_way s).2 ⟨one, same, fun n y i y0 hi => ?_, apart⟩
  have y0' : NotAll (Function.update y i (y i ++ cycle)) := by
    obtain ⟨j, hj⟩ := y0; refine ⟨j, ?_⟩
    by_cases ji : j = i
    · subst ji; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
    · rwa [Function.update_of_ne ji]
  rw [sq y0', sq y0]; exact the_squares_leave_none.round n y i y0 hi
end Minimal.Stages.Own.Two.Traces
#print axioms Minimal.Stages.Own.Two.Traces.NoTrace.the_squares
#print axioms Minimal.Stages.Own.Two.Traces.the_other_way
#print axioms Minimal.Stages.Own.Two.Traces.none_left_out
#print axioms Minimal.Stages.Own.Two.Traces.one_number_and_one_experiment
#print axioms Minimal.Stages.Own.Two.Traces.if_every_time
