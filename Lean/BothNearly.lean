/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import HowFarOff

/-!
**One experiment and one sentence, both only nearly.**
Let what's done to one of two be noticed at the other by no more than `η`. Let one moment, passed there and back through one half-silvered mirror, be found where it went in a part `p` of the times. Then no share of any run is off from the squares by more than `2 (1 - p) + 51 η` (`Near.both_nearly`). The bound is the same for every run, however long, and for any number of places.
How often is counted among the times that it's found, and it's the same run however its strips are called. Nothing is said of the order, of rounds, or of taking note.
The road:
1. What is done among the places of a group, and among the others, changes how often it's found in the group by no more than `η` (`Near.group`).
2. A group in which there are as many moments as places, and squares that add to the same, can be turned into single moments (`to_alike`). So any two runs with the same proportions agree to `8 η` (`Near.compare`): four things done lead from each to one and the same run, whatever the length.
3. In a run of single moments and pairs that cancel, places that have had the same are found as often, and so the line between squares and moments is exact there (`Near.the_line`).
4. Every run can be held against such a run, and so can the experiment (`Near.near_the_line`).
Last, "nearly" can be met by a rule that isn't the squares (`mostly_near`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Nearly
open Simple (turn val)
open Minimal.Stages.Own.Two.Order
open Minimal.Stages.Own.Two.Drift
open Minimal.Stages.Own.Two.Back (partly partly_found put_in put_in_left a_part_only splitter)

variable {n : ℕ}

/-! ## 1. What is put in, and groups of places -/

/-- it's the same run, however its strips are called, and however many more there are where it hasn't been -/
def SameRun (s : ∀ n, Runs n → Fin n → ℝ) : Prop := ∀ {n N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n), NotAll x → ∀ c, s N (among e x) (e c) = s n x c

/-- **what's done to one of two is noticed at the other by no more than `η`.** How often is counted among the times that it's found, and it's the same run however its strips are called -/
structure Near (s : ∀ n, Runs n → Fin n → ℝ) (η : ℝ) : Prop where
  one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1
  same : SameRun s
  apart : ∀ n (F : List (Doing n)), NothingLost F → ∀ y : Runs (n * 2), NotAll y → ∀ j, |atSecond (a := n) (b := 2) (s (n * 2)) (allOf (F.map (toFirst 2)) y) j - atSecond (a := n) (b := 2) (s (n * 2)) y j| ≤ η

/-- how often it's found at one of the places of `S` -/
noncomputable def part (s : ∀ n, Runs n → Fin n → ℝ) (x : Runs n) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, s n x i

/-- a sum over a group of places, and over the same group under other names -/
theorem over_group {N : ℕ} {A : Type*} [AddCommMonoid A] (e : Fin n ↪ Fin N) {S : Finset (Fin n)} {G : Finset (Fin N)} (hG : ∀ i, e i ∈ G ↔ i ∈ S) {g : Fin N → A} {g' : Fin n → A}
    (h1 : ∀ i, g (e i) = g' i) (h0 : ∀ i, (¬ ∃ a, e a = i) → g i = 0) : ∑ i ∈ G, g i = ∑ i ∈ S, g' i := by
  classical
  have : ∑ i ∈ S.map e, g i = ∑ i ∈ G, g i := Finset.sum_subset (fun i hi => by obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi; exact (hG a).2 ha) fun i hi hm =>
    h0 i fun ⟨a, ha⟩ => hm (Finset.mem_map.2 ⟨a, (hG a).1 (ha ▸ hi), ha⟩)
  rw [← this, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ => h1 i

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- never found where it hasn't been -/
theorem never_there {x : Runs n} (x0 : NotAll x) {i : Fin n} (e : x i = []) : s n x i = 0 := by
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
  have a := h.one _ x x0
  rw [Fin.sum_univ_succAbove _ i] at a
  have b : ∀ j, s (m + 1) x (i.succAbove j) = s m y j := fun j => by
    have := h.same (Fin.succAboveEmb i) y y0 j; rw [xy] at this; exact this
  simp only [b, h.one m y y0] at a; linarith

/-- a group is found as often under other names -/
theorem part_among {N : ℕ} (e : Fin n ↪ Fin N) {x : Runs n} (x0 : NotAll x) {S : Finset (Fin n)} {G : Finset (Fin N)} (hG : ∀ i, e i ∈ G ↔ i ∈ S) : part s (among e x) G = part s x S :=
  over_group e hG (fun i => h.same e x x0 i) fun _ hi => h.never_there (among_left e x0) (among_not e x hi)

/-- the places of a group and all the others -/
theorem part_rest [DecidableEq (Fin n)] {x : Runs n} (x0 : NotAll x) (S : Finset (Fin n)) : part s x Sᶜ = 1 - part s x S := by
  have := Finset.sum_add_sum_compl S (s n x); rw [h.one n x x0] at this; unfold part; linarith

/-- **what is done among the places of a group, and among the others, is hardly noticed in how often it's found in the group** -/
theorem group {F : List (Doing n)} (lost : NothingLost F) {S : Finset (Fin n)} (keeps : ∀ P ∈ F, ∀ i, P.src i ∈ S ↔ i ∈ S) {x : Runs n} (x0 : NotAll x) : |part s (allOf F x) S - part s x S| ≤ η := by
  classical
  let side : Fin n → Fin 2 := fun i => if i ∈ S then 1 else 0
  let e : Fin n ↪ Fin (n * 2) := ⟨fun i => two i (side i), fun a b q => by simpa using congrArg (firstOf (a := n) (b := 2)) q⟩
  have at_one : ∀ z : Runs n, NotAll z → atSecond (a := n) (b := 2) (s (n * 2)) (among e z) 1 = part s z S := fun z z0 => by
    unfold atSecond part
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ iS => h.never_there (among_left e z0) (among_not e z fun ⟨a, ha⟩ => iS (by
      have ha : two (a := n) (b := 2) a (side a) = two i 1 := ha
      have h1 : a = i := by simpa using congrArg (firstOf (a := n) (b := 2)) ha
      have h2 : side a = 1 := by simpa using congrArg (secondOf (a := n) (b := 2)) ha
      by_contra q; rw [h1] at h2; simp [side, q] at h2))]
    refine Finset.sum_congr rfl fun i iS => ?_
    have := h.same e z z0 i
    rwa [show e i = two i 1 from by show two i (side i) = _; simp [side, iS]] at this
  have col : ∀ (z : Runs n) i j, among e z (two i j) = if j = side i then z i else [] := fun z i j => by
    split_ifs with q
    · rw [q]; exact among_at e z i
    · exact among_not e z fun ⟨a, ha⟩ => q (by
        have ha : two (a := n) (b := 2) a (side a) = two i j := ha
        have h1 : a = i := by simpa using congrArg (firstOf (a := n) (b := 2)) ha
        have h2 : side a = j := by simpa using congrArg (secondOf (a := n) (b := 2)) ha
        rw [← h2, h1])
  have goes : allOf (F.map (toFirst 2)) (among e x) = among e (allOf F x) := by
    funext z
    obtain ⟨i, j, rfl⟩ : ∃ i j, z = two (a := n) (b := 2) i j := ⟨_, _, (two_of z).symm⟩
    rw [first_does, col]
    have k : ∀ P ∈ F, column (a := n) (b := 2) (among e x) j (P.src i) = if j = side i then x (P.src i) else [] := fun P hP => by
      show among e x (two (P.src i) j) = _
      rw [col]; simp only [side, keeps P hP i]
    unfold allOf
    rw [List.flatMap_congr fun P hP => by rw [k P hP]]
    split_ifs
    · rfl
    · simp
  have := h.apart n F lost (among e x) (among_left e x0) 1
  rwa [goes, at_one _ (still_there lost x0), at_one x x0] at this
end Near

/-! ## 2. A group whose moments and squares agree -/

/-- one thing done, and then what is done with each strip alone -/
def after (a j : ℕ) (L : List (Doing n)) : List (Doing n) := L.flatMap fun P => (swell n a j).map fun Q => ⟨P.src.trans Q.src, fun i => Q.steps (P.src i) + P.steps i⟩
theorem after_does (a j : ℕ) (L : List (Doing n)) (x : Runs n) : allOf (after a j L) x = allOf L (allOf (swell n a j) x) := by
  funext i
  simp only [allOf, after, List.flatMap_assoc, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun P _ => List.flatMap_congr fun Q _ => ?_
  rw [List.map_map]; simp only [Equiv.coe_trans, Function.comp]
  refine List.map_congr_left fun m _ => ?_
  rw [Nat.add_comm, Function.iterate_add_apply]; rfl
theorem after_sums (a j : ℕ) (L : List (Doing n)) (v : Fin n → ℂ) (i : Fin n) : sums (after a j L) v i = a * sums L v i := by
  have k : ∀ P : Doing n, (((swell n a j).map fun Q => (⟨P.src.trans Q.src, fun i => Q.steps (P.src i) + P.steps i⟩ : Doing n)).map fun R => I ^ R.steps i * v (R.src i)).sum = a * (I ^ P.steps i * v (P.src i)) := fun P => by
    have := swell_does a j v (P.src i)
    unfold sums at this
    rw [List.map_map]
    have q : ((swell n a j).map ((fun R : Doing n => I ^ R.steps i * v (R.src i)) ∘ fun Q => (⟨P.src.trans Q.src, fun i => Q.steps (P.src i) + P.steps i⟩ : Doing n))) = (swell n a j).map fun Q => I ^ P.steps i * (I ^ Q.steps (P.src i) * v (Q.src (P.src i))) :=
      List.map_congr_left fun Q _ => by simp only [Function.comp, Equiv.trans_apply]; rw [pow_add]; ring
    rw [q, List.sum_map_mul_left, this]; ring
  unfold sums after
  induction L with
  | nil => simp
  | cons P L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, k, List.map_cons, List.sum_cons]; ring

/-- **a group turned into single moments.** Swell all, so that in `K` there are as many moments as places, and squares that add to the same. Then two lists that lose nothing lead to one and the same run: one from the run itself, and one from the run in which `K` has a single moment at each place and the rest is only swelled -/
theorem to_alike {x : Runs n} {K : Finset (Fin n)} {a j : ℕ} (a0 : 0 < a) (len : (a + 2 * j) * ∑ i ∈ K, (x i).length = K.card) (am : a * a * ∑ i ∈ K, amt (x i) = K.card) :
    ∃ F E : List (Doing n), NothingLost F ∧ NothingLost E ∧ (∀ P ∈ F, ∀ i, i ∉ K → P.src i = i) ∧ (∀ P ∈ E, P.src = 1) ∧
      allOf F x = allOf E fun i => if i ∈ K then single else allOf (swell n a j) x i := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, y = allOf (swell n a j) x := ⟨_, rfl⟩
  have ylen : ∑ i ∈ K, (y i).length = K.card := by simp only [hy, swell_long]; rw [← Finset.mul_sum, len]
  have yam : ∑ i ∈ K, sq (cnt (y i)) = K.card := by
    simp only [← amt_sq, hy, swell_amt]; rw [← Nat.cast_sum, ← Finset.mul_sum, am]
  obtain ⟨M, g, h0, hM, alike, stays, rest⟩ := makes_alike K (fun i => cnt (y i)) yam
  have hh : ((16 * (sq g).toNat : ℕ) : ℂ) = 16 * (star (num g) * num g) := by
    rw [as_a_product, normSq_num]; push_cast
    have : (((sq g).toNat : ℤ) : ℂ) = (sq g : ℂ) := by rw [Int.toNat_of_nonneg h0.le]
    push_cast at this ⊢; rw [this]
  have N0 : 0 < 16 * (sq g).toNat := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = level K (pattern M) := ⟨_, rfl⟩
  have kP := pattern_keeps stays
  have does : ∀ v i, sums L v i = ∑ t, 4 * num (M i t) * v t := fun v i => by
    rw [hL, level_does, pattern_does]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have srcL : ∀ P ∈ L, ∀ i, i ∉ K → P.src i = i := fun P hP i hi => by
    rw [hL] at hP; simp only [level, List.mem_flatMap, Finset.mem_toList] at hP
    obtain ⟨p, hp, Q, hQ, hP⟩ := hP
    rw [one_src hP, in_around.1 hp i hi, kP Q hQ i hi]
  have num_star : ∀ v : G, num (star v) = star (num v) := fun v => by simp [num, Zsqrtd.re_star, Zsqrtd.im_star]
  have orth : ∀ b c, ∑ i, star (4 * num (M i b)) * (4 * num (M i c)) = if b = c then ((16 * (sq g).toNat : ℕ) : ℂ) else 0 := fun b c => by
    have e := congrArg num (hM b c)
    rw [num_sum] at e; simp only [num_mul, num_star] at e
    calc ∑ s, star (4 * num (M s b)) * (4 * num (M s c)) = 16 * ∑ s, star (num (M s b)) * num (M s c) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [star_mul]; simp; ring
      _ = _ := by rw [e, hh]; split_ifs <;> simp [num_mul, num_star, num_zero]
  have lostF : NothingLost (after a j L) := lossless_by (A := fun i t => a * (4 * num (M i t))) (N := a * a * (16 * (sq g).toNat)) (fun v i => by
      rw [after_sums, does, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring) (Nat.mul_pos (Nat.mul_pos a0 a0) N0) fun b c => by
    calc ∑ s, star ((a : ℂ) * (4 * num (M s b))) * (a * (4 * num (M s c))) = a * a * ∑ s, star (4 * num (M s b)) * (4 * num (M s c)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [star_mul' (a : ℂ)]; simp; ring
      _ = _ := by rw [orth]; split_ifs <;> simp
  obtain ⟨w, hw⟩ : ∃ w, w = allOf L y := ⟨_, rfl⟩
  have rowlen : ∀ i ∈ K, (w i).length = L.length := fun i hi => by rw [hw, hL]; exact level_row kP ylen hi
  have rowsum : ∀ i ∈ K, comesTo (w i) = (1 + I) * (4 * num g) := fun i hi => by
    rw [hw, comesTo_allOf, does, ← alike i hi, num_sum, ← Finset.sum_subset (Finset.subset_univ K) fun t _ ht => by
      have : M i t = 0 := by_contra fun e => ht (stays i t e fun it => ht (it ▸ hi)).2
      rw [this, num_zero]; ring]
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht => by rw [cnt_is, num_mul]; ring
  let E : List (Doing n) := (List.finRange L.length).map fun j : Fin L.length => ⟨1, fun i => if i ∈ K then stp ((w i).getD j (true, true)) else (L.get j).steps i⟩
  have made : allOf E (fun i => if i ∈ K then single else y i) = w := by
    funext i
    have b : allOf E (fun i => if i ∈ K then single else y i) i = (List.finRange L.length).flatMap fun j : Fin L.length => (if i ∈ K then single else y i).map turn^[if i ∈ K then stp ((w i).getD j (true, true)) else (L.get j).steps i] := by
      show (List.map _ _).flatMap _ = _
      rw [List.flatMap_map]; rfl
    rw [b]
    by_cases iK : i ∈ K
    · simp only [if_pos iK, List.map_cons, List.map_nil, stp_is]
      exact one_by_one _ (rowlen i iK)
    · simp only [if_neg iK]
      rw [by_the_list L fun P => (y i).map turn^[P.steps i], hw, allOf]
      exact List.flatMap_congr fun P hP => by rw [srcL P hP i iK]
  let p : Fin n → ℂ := fun i => (E.map fun P => I ^ P.steps i).sum
  have doesE : ∀ v i, sums E v i = p i * v i := fun v i => by
    have : ∀ P ∈ E, P.src = 1 := fun P hP => by simp only [E, List.mem_map] at hP; obtain ⟨j, _, rfl⟩ := hP; rfl
    simp only [sums, p]; rw [← List.sum_map_mul_right]; congr 1
    exact List.map_congr_left fun P hP => by rw [this P hP]; rfl
  have size : ∀ i, p i = 4 * num g := fun i => by
    by_cases iK : i ∈ K
    · have b := rowsum i iK
      rw [← made, comesTo_allOf, doesE] at b
      simp only [if_pos iK] at b
      have c : comesTo [(true, true)] = 1 + I := by simp [comesTo, val]
      rw [c, mul_comm] at b; exact mul_left_cancel₀ one_I b
    · have b := does (Pi.single i 1) i
      rw [Finset.sum_eq_single i (fun b _ bc => by simp [Pi.single_eq_of_ne bc]) (by simp), rest i iK] at b
      simp only [Pi.single_eq_same, mul_one] at b
      rw [← b]; simp only [p, E, sums, List.map_map]
      have c : L.map (fun P => I ^ P.steps i * (Pi.single i 1 : Fin n → ℂ) (P.src i)) = L.map fun P => I ^ P.steps i := List.map_congr_left fun P hP => by rw [srcL P hP i iK]; simp
      rw [c]
      have d : L.map (fun P => I ^ P.steps i) = (List.finRange L.length).map fun j => I ^ (L.get j).steps i := by
        conv_lhs => rw [show L = (List.finRange L.length).map L.get from List.ext_getElem (by simp) fun k h1 h2 => by simp]
        rw [List.map_map]; rfl
      rw [d]; congr 1; exact List.map_congr_left fun j _ => by simp [iK]
  have lostE : NothingLost E := lossless_by (A := fun i t => if i = t then p i else 0) (fun v i => by rw [doesE]; simp) N0 fun b c => by
    rw [hh]
    by_cases bc : b = c
    · subst bc; rw [if_pos rfl, Finset.sum_eq_single b (fun s _ sa => by simp [sa]) (by simp)]; simp [size]; ring
    · rw [if_neg bc]; refine Finset.sum_eq_zero fun s _ => ?_
      by_cases sa : s = b
      · subst sa; simp [bc]
      · simp [sa]
  refine ⟨after a j L, E, lostF, lostE, fun P hP i hi => ?_, fun P hP => ?_, ?_⟩
  · simp only [after, List.mem_flatMap, List.mem_map] at hP
    obtain ⟨P', hP', Q, hQ, rfl⟩ := hP
    simp only [Equiv.trans_apply, srcL P' hP' i hi, swell_stays Q hQ, Equiv.Perm.coe_one, id]
  · simp only [E, List.mem_map] at hP; obtain ⟨j, _, rfl⟩ := hP; rfl
  · rw [after_does, ← hy, ← hw, ← made]

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- two steps for that: from the run to where both lead, and from there to the other run -/
theorem alike {x : Runs n} (x0 : NotAll x) {K : Finset (Fin n)} (K0 : K.Nonempty) {a j : ℕ} (a0 : 0 < a) (len : (a + 2 * j) * ∑ i ∈ K, (x i).length = K.card) (am : a * a * ∑ i ∈ K, amt (x i) = K.card)
    {S : Finset (Fin n)} (whole : (∀ i ∈ K, i ∈ S) ∨ ∀ i ∈ K, i ∉ S) :
    NotAll (fun i => if i ∈ K then single else allOf (swell n a j) x i) ∧ |part s x S - part s (fun i => if i ∈ K then single else allOf (swell n a j) x i) S| ≤ 2 * η := by
  obtain ⟨F, E, lF, lE, sF, sE, e⟩ := to_alike a0 len am
  have Z0 : NotAll (fun i => if i ∈ K then single else allOf (swell n a j) x i) := by
    obtain ⟨i, hi⟩ := K0
    exact ⟨i, by simp only [if_pos hi]; simp [comesTo, val]; exact one_I⟩
  refine ⟨Z0, ?_⟩
  have kF : ∀ P ∈ F, ∀ i, P.src i ∈ S ↔ i ∈ S := fun P hP i => by
    by_cases iK : i ∈ K
    · have : P.src i ∈ K := by
        by_contra q
        have := sF P hP _ q
        exact q (by rw [P.src.injective this]; exact iK)
      rcases whole with w | w
      · exact ⟨fun _ => w i iK, fun _ => w _ this⟩
      · exact ⟨fun q => absurd q (w _ this), fun q => absurd q (w i iK)⟩
    · rw [sF P hP i iK]
  have a1 := h.group lF kF x0
  have a2 := h.group (S := S) lE (fun P hP i => by rw [sE P hP]; rfl) Z0
  rw [e] at a1
  calc _ = |-(part s (allOf E fun i => if i ∈ K then single else allOf (swell n a j) x i) S - part s x S) + (part s (allOf E fun i => if i ∈ K then single else allOf (swell n a j) x i) S - part s (fun i => if i ∈ K then single else allOf (swell n a j) x i) S)| := by congr 1; ring
    _ ≤ _ := by refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith
end Near

/-- the run that both groups lead to: single moments at the `k₂` places of the one, and at the `k₁` places of the other single moments swelled -/
def settled (k₁ k₂ a j : ℕ) : Runs (k₁ + k₂) := Fin.append (fun _ => allOf (swell 1 a j) (fun _ => single) 0) fun _ => single

theorem settled_first (k₁ k₂ a j : ℕ) (i : Fin k₁) : settled k₁ k₂ a j (Fin.castAdd k₂ i) = allOf (swell 1 a j) (fun _ => single) 0 := by unfold settled; rw [Fin.append_left]
theorem settled_last (k₁ k₂ a j : ℕ) (i : Fin k₂) : settled k₁ k₂ a j (Fin.natAdd k₁ i) = single := by unfold settled; rw [Fin.append_right]
theorem swell_at (a j : ℕ) (x : Runs n) (i : Fin n) {l : List (Bool × Bool)} (e : x i = l) : allOf (swell n a j) x i = allOf (swell 1 a j) (fun _ => l) 0 := by
  subst e
  have k : ∀ (m : ℕ) (y : Runs m) (c : Fin m), allOf (swell m a j) y c = (List.replicate a (0 : ℕ) ++ (List.replicate j [0, 2]).flatten).flatMap fun t => (y c).map turn^[t] := fun m y c => by
    have cr : (Back.crossed m j).flatMap (fun P => (y (P.src c)).map turn^[P.steps c]) = (List.replicate j [0, 2]).flatten.flatMap fun t => (y c).map turn^[t] := by
      clear x i
      induction j with
      | zero => simp [Back.crossed]
      | succ j ih => rw [Back.crossed_succ, List.replicate_succ, List.flatten_cons, List.flatMap_append, ← ih]; simp
    unfold allOf swell
    rw [List.flatMap_append, List.flatMap_append, cr]; congr 1
    induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatMap_cons, ih]; rfl
  rw [k, k]

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- **the way there takes four steps,** whatever the run -/
theorem settles [DecidableEq (Fin n)] {x : Runs n} (x0 : NotAll x) (S : Finset (Fin n)) {k₁ k₂ a₁ j₁ a₂ j₂ : ℕ} (n1 : n ≤ k₁) (n2 : n ≤ k₂) (a10 : 0 < a₁) (a20 : 0 < a₂) (k10 : 0 < k₁) (k20 : 0 < k₂)
    (e1 : (a₁ + 2 * j₁) * ∑ i ∈ Sᶜ, (x i).length = k₁) (e2 : a₁ * a₁ * ∑ i ∈ Sᶜ, amt (x i) = k₁)
    (e3 : (a₂ + 2 * j₂) * ((a₁ + 2 * j₁) * ∑ i ∈ S, (x i).length) = k₂) (e4 : a₂ * a₂ * (a₁ * a₁ * ∑ i ∈ S, amt (x i)) = k₂) :
    |part s x S - part s (settled k₁ k₂ a₂ j₂) (Finset.univ.map (Fin.natAddEmb k₁))| ≤ 4 * η := by
  have ne : ∀ (i : Fin k₁) (k : Fin k₂), Fin.castAdd k₂ i ≠ Fin.natAdd k₁ k := fun i k e => by have := congrArg Fin.val e; simp at this; have := i.isLt; omega
  let e : Fin n ↪ Fin (k₁ + k₂) := ⟨fun i => if i ∈ S then Fin.natAdd k₁ (Fin.castLE n2 i) else Fin.castAdd k₂ (Fin.castLE n1 i), fun a b q => by
    simp only at q
    split_ifs at q
    · exact Fin.castLE_injective n2 (Fin.natAdd_injective _ _ q)
    · exact absurd q.symm (ne _ _)
    · exact absurd q (ne _ _)
    · exact Fin.castLE_injective n1 (Fin.castAdd_injective _ _ q)⟩
  let G : Finset (Fin (k₁ + k₂)) := Finset.univ.map (Fin.natAddEmb k₁)
  let H : Finset (Fin (k₁ + k₂)) := Finset.univ.map (Fin.castAddEmb k₂)
  have inG : ∀ i, Fin.natAdd k₁ i ∈ G := fun i => Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have inH : ∀ i, Fin.castAdd k₂ i ∈ H := fun i => Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have notG : ∀ i, Fin.castAdd k₂ i ∉ G := fun i q => by obtain ⟨k, _, hk⟩ := Finset.mem_map.1 q; exact ne i k hk.symm
  have notH : ∀ i, Fin.natAdd k₁ i ∉ H := fun i q => by obtain ⟨k, _, hk⟩ := Finset.mem_map.1 q; exact ne k i hk
  have eG : ∀ i, e i ∈ G ↔ i ∈ S := fun i => by
    show (if i ∈ S then _ else _) ∈ G ↔ _
    split_ifs with q
    · exact ⟨fun _ => q, fun _ => inG _⟩
    · exact ⟨fun r => absurd r (notG _), fun r => absurd r q⟩
  have eH : ∀ i, e i ∈ H ↔ i ∈ Sᶜ := fun i => by
    rw [Finset.mem_compl]
    show (if i ∈ S then _ else _) ∈ H ↔ _
    split_ifs with q
    · exact ⟨fun r => absurd r (notH _), fun r => absurd q r⟩
    · exact ⟨fun _ => q, fun _ => inH _⟩
  have X0 := among_left e x0
  have tot : ∀ (f : List (Bool × Bool) → ℕ), f [] = 0 → ∀ {A : Finset (Fin (k₁ + k₂))} {B : Finset (Fin n)}, (∀ i, e i ∈ A ↔ i ∈ B) → ∑ i ∈ A, f (among e x i) = ∑ i ∈ B, f (x i) := fun f f0 A B hA =>
    over_group e hA (fun i => by rw [among_at]) fun i hi => by rw [among_not e x hi, f0]
  have cG : G.card = k₂ := by simp [G]
  have cH : H.card = k₁ := by simp [H]
  -- the others become single moments
  obtain ⟨Z0, b1⟩ := h.alike X0 (K := H) (a := a₁) (j := j₁) (S := G) (Finset.card_pos.1 (by rw [cH]; exact k10)) a10 (by rw [tot List.length rfl eH, cH, e1]) (by rw [tot amt amt_nil eH, cH, e2])
    (.inr fun i hi q => by obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hi; exact notG k q)
  rw [h.part_among e x0 eG] at b1
  -- and then the group itself
  have onG : ∀ i ∈ G, i ∉ H := fun i hi q => by obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 hi; exact notH k q
  obtain ⟨_, b2⟩ := h.alike Z0 (K := G) (a := a₂) (j := j₂) (S := G) (Finset.card_pos.1 (by rw [cG]; exact k20)) a20
    (by rw [Finset.sum_congr rfl fun i hi => by rw [if_neg (onG i hi), swell_long], ← Finset.mul_sum, tot List.length rfl eG, cG, e3])
    (by rw [Finset.sum_congr rfl fun i hi => by rw [if_neg (onG i hi), swell_amt], ← Finset.mul_sum, tot amt amt_nil eG, cG, e4]) (.inl fun _ hi => hi)
  have same' : (fun i => if i ∈ G then single else allOf (swell (k₁ + k₂) a₂ j₂) (fun i => if i ∈ H then single else allOf (swell (k₁ + k₂) a₁ j₁) (among e x) i) i) = settled k₁ k₂ a₂ j₂ := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [if_neg (notG i), swell_at a₂ j₂ _ _ (if_pos (inH i)), settled_first]
    · rw [if_pos (inG i), settled_last]
  rw [same'] at b2
  have := abs_sub_le (part s x S) (part s (fun i => if i ∈ H then single else allOf (swell (k₁ + k₂) a₁ j₁) (among e x) i) G) (part s (settled k₁ k₂ a₂ j₂) G)
  linarith

/-- **two runs with the same proportions:** a group is found nearly as often in the one as in the other. Eight steps, however long the runs -/
theorem compare {m : ℕ} {x : Runs n} {y : Runs m} (x0 : NotAll x) (y0 : NotAll y) {S : Finset (Fin n)} {R : Finset (Fin m)} {σ μ : ℕ} (σ0 : 0 < σ) (μ0 : 0 < μ)
    (A : 0 < ∑ i ∈ S, amt (x i)) (A' : 0 < ∑ i ∈ Sᶜ, amt (x i))
    (r1 : ∑ i ∈ R, amt (y i) = σ * σ * ∑ i ∈ S, amt (x i)) (r2 : ∑ i ∈ Rᶜ, amt (y i) = σ * σ * ∑ i ∈ Sᶜ, amt (x i))
    (r3 : ∑ i ∈ R, (y i).length = μ * ∑ i ∈ S, (x i).length) (r4 : ∑ i ∈ Rᶜ, (y i).length = μ * ∑ i ∈ Sᶜ, (x i).length) : |part s x S - part s y R| ≤ 8 * η := by
  have some' : ∀ {B : Finset (Fin n)}, 0 < ∑ i ∈ B, amt (x i) → 0 < ∑ i ∈ B, (x i).length := fun {B} hB => by
    obtain ⟨i, hi, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB.ne'
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, List.length_pos_iff.2 fun e => q (by rw [e, amt_nil])⟩
  have l0 := some' A; have l0' := some' A'
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i ∈ S, amt (x i) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a, a = ∑ i ∈ Sᶜ, amt (x i) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ a, a = ∑ i ∈ S, (x i).length := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ a, a = ∑ i ∈ Sᶜ, (x i).length := ⟨_, rfl⟩
  rw [← ha] at A r1; rw [← ha'] at A' r2; rw [← hl] at l0 r3; rw [← hl'] at l0' r4
  -- the numbers of the four swellings
  obtain ⟨e, he⟩ : ∃ e, e = n + m + 1 := ⟨_, rfl⟩
  have e0 : 0 < e := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * μ * l' * e := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * μ * l' * (e * e) * (σ * σ) * a' := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = μ * l' * e := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have tu : t = 2 * u := by rw [ht, hu]; ring
  have cu : c = 4 * u * (e * (σ * σ) * a') := by rw [hc, hu]; ring
  have w0 : 0 < e * (σ * σ) * a' := by positivity
  have j1 : σ * t + 2 * (2 * μ * u * (e * (σ * σ) * a') - σ * u) = μ * c := by
    have : σ * u ≤ 2 * μ * u * (e * (σ * σ) * a') := by
      calc σ * u ≤ (σ * u) * (2 * μ * (e * σ * a')) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    rw [Nat.mul_sub, tu, cu]
    have k : 2 * (2 * μ * u * (e * (σ * σ) * a')) = μ * (4 * u * (e * (σ * σ) * a')) := by ring
    have k' : σ * (2 * u) = 2 * (σ * u) := by ring
    omega
  have j1' : t + 2 * (2 * u * (e * (σ * σ) * a') - u) = c := by
    have : u ≤ 2 * u * (e * (σ * σ) * a') := by
      calc u ≤ u * (2 * (e * (σ * σ) * a')) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    rw [Nat.mul_sub, tu, cu]
    have k : 2 * (2 * u * (e * (σ * σ) * a')) = 4 * u * (e * (σ * σ) * a') := by ring
    omega
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = t * t * (σ * σ) * a := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2, L2 = c * μ * l := ⟨_, rfl⟩
  have A20 : 0 < A2 := by rw [hA2]; positivity
  have L20 : 0 < L2 := by rw [hL2]; positivity
  have j2 : 2 * L2 * e + 2 * (2 * L2 * (e * e) * A2 - L2 * e) = 4 * L2 * (e * e) * A2 := by
    have : L2 * e ≤ 2 * L2 * (e * e) * A2 := by
      calc L2 * e ≤ (L2 * e) * (2 * e * A2) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    rw [Nat.mul_sub]
    have k : 2 * (2 * L2 * (e * e) * A2) = 4 * L2 * (e * e) * A2 := by ring
    have k' : 2 * L2 * e = 2 * (L2 * e) := by ring
    omega
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = t * t * (σ * σ) * a' := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = 4 * L2 * (e * e) * A2 * L2 := ⟨_, rfl⟩
  have k1c : c * μ * l' = k₁ := by rw [hk₁, tu, cu, hu]; ring
  have b1 : e ≤ k₁ := by
    rw [hk₁, ht]
    calc e ≤ e * (4 * μ * μ * l' * l' * e * (σ * σ) * a') := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have b2 : e ≤ k₂ := by
    rw [hk₂]
    calc e ≤ e * (4 * L2 * e * A2 * L2) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have X := h.settles x0 S (k₁ := k₁) (k₂ := k₂) (a₁ := σ * t) (a₂ := 2 * L2 * e) (j₂ := 2 * L2 * (e * e) * A2 - L2 * e) (by omega) (by omega) (by positivity) (by positivity) (by omega) (by omega)
    (by rw [j1, ← hl', ← k1c]; ring) (by rw [← ha', hk₁]; ring) (by rw [j1, j2, ← hl, hk₂, hL2]; ring) (by rw [← ha, hk₂, hA2]; ring)
  have Y := h.settles y0 R (k₁ := k₁) (k₂ := k₂) (a₁ := t) (a₂ := 2 * L2 * e) (j₂ := 2 * L2 * (e * e) * A2 - L2 * e) (by omega) (by omega) (by positivity) (by positivity) (by omega) (by omega)
    (by rw [j1', r4, ← k1c]; ring) (by rw [r2, hk₁]; ring) (by rw [j1', j2, r3, hk₂, hL2]; ring) (by rw [r1, hk₂, hA2]; ring)
  rw [abs_sub_comm] at Y
  have := abs_sub_le (part s x S) (part s (settled k₁ k₂ (2 * L2 * e) (2 * L2 * (e * e) * A2 - L2 * e)) (Finset.univ.map (Fin.natAddEmb k₁))) (part s y R)
  linarith
end Near

/-! ## 3. Runs of single moments and pairs, where the line is exact -/

/-- `K` single moments and `D` pairs that cancel, each at a place of its own -/
def simply (K D : ℕ) : Runs (K + D) := Fin.append (fun _ => single) fun _ => Drift.pair
theorem simply_first (K D : ℕ) (i : Fin K) : simply K D (Fin.castAdd D i) = single := by unfold simply; rw [Fin.append_left]
theorem simply_last (K D : ℕ) (i : Fin D) : simply K D (Fin.natAdd K i) = Drift.pair := by unfold simply; rw [Fin.append_right]
theorem single_left : comesTo single ≠ 0 := fun e => by have := amt_zero.2 e; rw [amt_single] at this; omega

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- places that have had the same are found as often -/
theorem as_often {x : Runs n} (x0 : NotAll x) {i j : Fin n} (e : x i = x j) : s n x i = s n x j := by
  have k : among (Equiv.swap i j).toEmbedding x = x := by
    funext z
    have := among_at (Equiv.swap i j).toEmbedding x (Equiv.swap i j z)
    simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_self] at this
    rw [this]
    by_cases zi : z = i
    · rw [zi, Equiv.swap_apply_left, e]
    · by_cases zj : z = j
      · rw [zj, Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne zi zj]
  have := h.same (Equiv.swap i j).toEmbedding x x0 j
  rwa [k, Equiv.toEmbedding_apply, Equiv.swap_apply_right] at this

/-- **in such a run the shares are `u` parts the squares and `1 - u` parts the moments, exactly** -/
theorem the_line {K D : ℕ} (K0 : 0 < K) : ∃ u : ℝ, ∀ k d, k ≤ K → d ≤ D → ∃ R : Finset (Fin (K + D)), ∑ i ∈ R, amt (simply K D i) = k ∧ ∑ i ∈ Rᶜ, amt (simply K D i) = K - k ∧
    ∑ i ∈ R, (simply K D i).length = k + 2 * d ∧ ∑ i ∈ Rᶜ, (simply K D i).length = (K + 2 * D) - (k + 2 * d) ∧
    part s (simply K D) R = u * (k / K) + (1 - u) * (((k + 2 * d : ℕ) : ℝ) / ((K + 2 * D : ℕ) : ℝ)) := by
  classical
  have x0 : NotAll (simply K D) := ⟨Fin.castAdd D ⟨0, K0⟩, by rw [simply_first]; exact single_left⟩
  obtain ⟨α, hα⟩ : ∃ α, ∀ i : Fin K, s _ (simply K D) (Fin.castAdd D i) = α := ⟨_, fun i => h.as_often x0 (j := Fin.castAdd D ⟨0, K0⟩) (by rw [simply_first, simply_first])⟩
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i : Fin D, s _ (simply K D) (Fin.natAdd K i) = β := by
    by_cases D0 : 0 < D
    · exact ⟨_, fun i => h.as_often x0 (j := Fin.natAdd K ⟨0, D0⟩) (by rw [simply_last, simply_last])⟩
    · exact ⟨0, fun i => absurd i.pos D0⟩
  have all := h.one _ _ x0
  rw [Fin.sum_univ_add] at all; simp only [hα, hβ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  refine ⟨K * (α - β / 2), fun k d kK dD => ?_⟩
  obtain ⟨A, _, cA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K))) (n := k) (by simpa using kK)
  obtain ⟨B, _, cB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin D))) (n := d) (by simpa using dD)
  let R : Finset (Fin (K + D)) := A.map (Fin.castAddEmb D) ∪ B.map (Fin.natAddEmb K)
  have dis : Disjoint (A.map (Fin.castAddEmb D)) (B.map (Fin.natAddEmb K)) := Finset.disjoint_left.2 fun i ha hb => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.1 ha; obtain ⟨q, _, e⟩ := Finset.mem_map.1 hb
    have := congrArg Fin.val e; simp at this; have := p.isLt; omega
  have over : ∀ {M : Type} [AddCommMonoid M] (f : Fin (K + D) → M) (a b : M), (∀ i, f (Fin.castAdd D i) = a) → (∀ i, f (Fin.natAdd K i) = b) → ∑ i ∈ R, f i = k • a + d • b := fun f a b ha hb => by
    rw [Finset.sum_union dis, Finset.sum_map, Finset.sum_map]; simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, ha, hb, Finset.sum_const, cA, cB]
  have full : ∀ (f : Fin (K + D) → ℕ) (a b : ℕ), (∀ i, f (Fin.castAdd D i) = a) → (∀ i, f (Fin.natAdd K i) = b) → ∑ i, f i = K * a + D * b := fun f a b ha hb => by
    rw [Fin.sum_univ_add]; simp [ha, hb]
  have a1 := over (fun i => amt (simply K D i)) 1 0 (fun i => by rw [simply_first, amt_single]) fun i => by rw [simply_last, amt_pair]
  have a2 := over (fun i => (simply K D i).length) 1 2 (fun i => by rw [simply_first]; rfl) fun i => by rw [simply_last]; rfl
  have b1 := full (fun i => amt (simply K D i)) 1 0 (fun i => by rw [simply_first, amt_single]) fun i => by rw [simply_last, amt_pair]
  have b2 := full (fun i => (simply K D i).length) 1 2 (fun i => by rw [simply_first]; rfl) fun i => by rw [simply_last]; rfl
  have c1 := Finset.sum_add_sum_compl R fun i => amt (simply K D i); have c2 := Finset.sum_add_sum_compl R fun i => (simply K D i).length
  simp only [smul_eq_mul] at a1 a2
  refine ⟨R, by rw [a1]; ring, by omega, by rw [a2]; ring, by omega, ?_⟩
  unfold part; rw [over (fun i => s _ (simply K D) i) α β hα hβ]
  have K1 : (K : ℝ) ≠ 0 := by positivity
  have KD : ((K + 2 * D : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [nsmul_eq_mul]
  have e : 1 - K * (α - β / 2) = ((K + 2 * D : ℕ) : ℝ) * (β / 2) := by push_cast; linarith
  rw [e]; push_cast at KD ⊢; field_simp; ring
end Near

/-! ## 4. Every group of every run is near the line -/

/-- which of the first places a place belongs to -/
def fold : Fin (n + n) → Fin n := Fin.addCases id id
theorem fold_first (i : Fin n) : fold (Fin.castAdd n i) = i := by unfold fold; rw [Fin.addCases_left]; rfl
theorem fold_last (i : Fin n) : fold (Fin.natAdd n i) = i := by unfold fold; rw [Fin.addCases_right]; rfl
theorem spread_src {a b : G} {P : Doing (n + n)} (hP : P ∈ pattern (Drift.spread a b)) (i : Fin (n + n)) : fold (P.src i) = fold i := by
  simp only [pattern, List.mem_flatMap, List.mem_finRange, true_and] at hP
  obtain ⟨p, q, k, hk, hP⟩ := hP
  have K0 : Drift.spread a b p q ≠ 0 := fun e => by rw [e] at hk; simp [ks] at hk
  have src : P.src = Equiv.swap p q := by simp only [hand, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  have pq : fold p = fold q := by
    revert K0
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;> intro K0 <;>
      simp only [Drift.spread, Fin.addCases_left, Fin.addCases_right] at K0 <;> simp only [fold_first, fold_last] <;> exact by_contra fun e => K0 (if_neg e)
  rw [src]
  by_cases ip : i = p
  · subst ip; rw [Equiv.swap_apply_left, pq]
  · by_cases iq : i = q
    · subst iq; rw [Equiv.swap_apply_right, pq]
    · rw [Equiv.swap_apply_of_ne_of_ne ip iq]

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- **for two runs there is one line, and every group of either that comes to something is near it** -/
theorem near_the_line [DecidableEq (Fin n)] {x : Runs n} (x0 : NotAll x) : ∃ L : ℕ, 0 < L ∧ ∀ {σ μ K D : ℕ} {u : ℝ}, 0 < σ → 0 < μ → K = 2 * σ * (2 * σ) * (200 * (∑ i, amt (x i)) * ∑ i, amt (x i)) →
    K + 2 * D = 2 * μ * (L * ∑ i, (x i).length) → K ≤ 2 * μ →
    (∀ k d, k ≤ K → d ≤ D → ∃ R : Finset (Fin (K + D)), ∑ i ∈ R, amt (simply K D i) = k ∧ ∑ i ∈ Rᶜ, amt (simply K D i) = K - k ∧
      ∑ i ∈ R, (simply K D i).length = k + 2 * d ∧ ∑ i ∈ Rᶜ, (simply K D i).length = (K + 2 * D) - (k + 2 * d) ∧
      part s (simply K D) R = u * (k / K) + (1 - u) * (((k + 2 * d : ℕ) : ℝ) / ((K + 2 * D : ℕ) : ℝ))) →
    ∀ S : Finset (Fin n), 0 < ∑ i ∈ S, amt (x i) →
      |part s x S - (u * (((∑ i ∈ S, amt (x i) : ℕ) : ℝ) / ((∑ i, amt (x i) : ℕ) : ℝ)) + (1 - u) * (((∑ i ∈ S, (x i).length : ℕ) : ℝ) / ((∑ i, (x i).length : ℕ) : ℝ)))| ≤ 17 * η := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, amt (x i) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, (x i).length := ⟨_, rfl⟩
  rw [← hA, ← hT]
  obtain ⟨k, hk⟩ := id x0
  have A0 : 0 < A := by rw [hA]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero fun e => hk (amt_zero.1 e)⟩
  have T0 : 0 < T := by rw [hT]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, List.length_pos_iff.2 fun e => hk (by rw [e]; simp [comesTo])⟩
  obtain ⟨a, b, a0, b0, ab⟩ := two_parts A0
  obtain ⟨F, hF⟩ : ∃ F, F = pattern (Drift.spread (n := n) a b) := ⟨_, rfl⟩
  have lost : NothingLost F := by rw [hF]; exact pattern_loses_nothing (by omega) (spread_ok ab)
  have srcF : ∀ P ∈ F, ∀ i, fold (P.src i) = fold i := fun P hP i => spread_src (by rw [← hF]; exact hP) i
  have ab' : (sq a).toNat + (sq b).toNat = 50 * A := by omega
  obtain ⟨y, hy⟩ : ∃ y, y = allOf F (Drift.wide n x) := ⟨_, rfl⟩
  have y0 : NotAll y := by rw [hy]; exact still_there lost (wide_left n x0)
  have y1 : ∀ i, amt (y (Fin.castAdd n i)) = 4 * (sq a).toNat * amt (x i) := fun i => by rw [hy, hF, (spread_does a b (fun i => wide_new n x i) i).1, wide_at]
  have y2 : ∀ i, amt (y (Fin.natAdd n i)) = 4 * (sq b).toNat * amt (x i) := fun i => by rw [hy, hF, (spread_does a b (fun i => wide_new n x i) i).2, wide_at]
  -- how many moments a group and its partners have
  have yl : ∀ S : Finset (Fin n), ∑ i ∈ S, (y (Fin.castAdd n i)).length + ∑ i ∈ S, (y (Fin.natAdd n i)).length = F.length * ∑ i ∈ S, (x i).length := fun S => by
    have e : ∀ i, allOf F (Drift.wide n fun i => if i ∈ S then x i else []) i = if fold i ∈ S then y i else [] := fun i => by
      have w : ∀ j, Drift.wide n (fun i => if i ∈ S then x i else []) j = if fold j ∈ S then Drift.wide n x j else [] := fun j => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [wide_at, wide_at, fold_first]
        · rw [wide_new, wide_new, ite_self]
      rw [hy]; unfold allOf
      rw [List.flatMap_congr fun P hP => by rw [w, srcF P hP i]]
      split_ifs
      · rfl
      · simp
    have := as_many F (Drift.wide n fun i => if i ∈ S then x i else [])
    rw [wide_sum n _ List.length rfl, Fin.sum_univ_add] at this
    simp only [e, fold_first, fold_last, apply_ite List.length, List.length_nil, Finset.sum_ite_mem, Finset.univ_inter] at this
    exact this
  have L0 : 0 < F.length := by
    refine Nat.pos_of_ne_zero fun e => ?_
    obtain ⟨i, hi⟩ := y0
    exact hi (by rw [hy, List.length_eq_zero_iff.1 e]; simp [allOf, comesTo])
  refine ⟨F.length, L0, fun {σ μ K D u} σ0 μ0 hK hD big line S hS => ?_⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have yA : ∑ i, amt (y i) = 200 * A * A := by
    rw [Fin.sum_univ_add]; simp only [y1, y2]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← hA, ← add_mul, ← mul_add, ab']; ring
  have yT : ∑ i, (y i).length = F.length * T := by rw [Fin.sum_univ_add, yl, ← hT]
  -- a group of the spread run that comes to something, with others that do
  have one' : ∀ P : Finset (Fin (n + n)), 0 < ∑ i ∈ P, amt (y i) → 0 < ∑ i ∈ Pᶜ, amt (y i) →
      |part s y P - (u * (((∑ i ∈ P, amt (y i) : ℕ) : ℝ) / ((200 * A * A : ℕ) : ℝ)) + (1 - u) * (((∑ i ∈ P, (y i).length : ℕ) : ℝ) / ((F.length * T : ℕ) : ℝ)))| ≤ 8 * η := fun P h1 h2 => by
    have pos : ∀ {B : Finset (Fin (n + n))}, 0 < ∑ i ∈ B, amt (y i) → 0 < ∑ i ∈ B, (y i).length := fun {B} hB => by
      obtain ⟨i, hi, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB.ne'
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, hi, List.length_pos_iff.2 fun e => q (by rw [e, amt_nil])⟩
    have l1 := pos h1; have l2 := pos h2
    have c1 := Finset.sum_add_sum_compl P fun i => amt (y i); have c2 := Finset.sum_add_sum_compl P fun i => (y i).length
    rw [yA] at c1; rw [yT] at c2
    obtain ⟨p, hp⟩ : ∃ p, p = ∑ i ∈ P, amt (y i) := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p, p = ∑ i ∈ Pᶜ, amt (y i) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ p, p = ∑ i ∈ P, (y i).length := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ p, p = ∑ i ∈ Pᶜ, (y i).length := ⟨_, rfl⟩
    rw [← hp, ← hp'] at c1; rw [← hq, ← hq'] at c2; rw [← hq] at l1; rw [← hq'] at l2
    have K' : K = 2 * σ * (2 * σ) * p + 2 * σ * (2 * σ) * p' := by rw [hK, ← c1]; ring
    have D' : K + 2 * D = 2 * μ * q + 2 * μ * q' := by rw [hD, ← c2]; ring
    have m1 : 2 * μ ≤ 2 * μ * q := Nat.le_mul_of_pos_right _ l1
    have m2 : 2 * μ ≤ 2 * μ * q' := Nat.le_mul_of_pos_right _ l2
    have ev : 2 * σ * (2 * σ) * p = 2 * (2 * σ * σ * p) := by ring
    have ev' : 2 * σ * (2 * σ) * p' = 2 * (2 * σ * σ * p') := by ring
    have ew : 2 * μ * q = 2 * (μ * q) := by ring
    have ew' : 2 * μ * q' = 2 * (μ * q') := by ring
    have kd : 2 * σ * (2 * σ) * p + 2 * (μ * q - 2 * σ * σ * p) = 2 * μ * q := by omega
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := line (2 * σ * (2 * σ) * p) (μ * q - 2 * σ * σ * p) (by omega) (by omega)
    rw [kd] at r3 r4 r5
    have := h.compare y0 (y := simply K D) ⟨Fin.castAdd D ⟨0, K0⟩, by rw [simply_first]; exact single_left⟩ (S := P) (R := R) (σ := 2 * σ) (μ := 2 * μ) (by omega) (by omega) h1 h2
      (by rw [r1, ← hp]) (by rw [r2, ← hp']; omega) (by rw [r3, ← hq]) (by rw [r4, ← hq']; omega)
    rw [r5, hD, hK] at this
    have f1 : ((2 * σ * (2 * σ) * p : ℕ) : ℝ) / ((2 * σ * (2 * σ) * (200 * A * A) : ℕ) : ℝ) = ((p : ℕ) : ℝ) / ((200 * A * A : ℕ) : ℝ) := by
      rw [Nat.cast_mul _ p, Nat.cast_mul _ (200 * A * A)]; exact mul_div_mul_left _ _ (by positivity)
    have f2 : ((2 * μ * q : ℕ) : ℝ) / ((2 * μ * (F.length * T) : ℕ) : ℝ) = ((q : ℕ) : ℝ) / ((F.length * T : ℕ) : ℝ) := by
      rw [Nat.cast_mul _ q, Nat.cast_mul _ (F.length * T)]; exact mul_div_mul_left _ _ (by positivity)
    rw [f1, f2, hp, hq] at this; exact this
  -- the group itself, and its partners
  let P₁ : Finset (Fin (n + n)) := S.map (Fin.castAddEmb n)
  let P₂ : Finset (Fin (n + n)) := S.map (Fin.natAddEmb n)
  have dis : Disjoint P₁ P₂ := Finset.disjoint_left.2 fun i ha hb => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.1 ha; obtain ⟨q, _, e⟩ := Finset.mem_map.1 hb
    have := congrArg Fin.val e; simp at this; have := p.isLt; omega
  have s1 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (n + n) → M), ∑ i ∈ P₁, f i = ∑ i ∈ S, f (Fin.castAdd n i) := fun f => by rw [Finset.sum_map]; rfl
  have s2 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (n + n) → M), ∑ i ∈ P₂, f i = ∑ i ∈ S, f (Fin.natAdd n i) := fun f => by rw [Finset.sum_map]; rfl
  have p1 : ∑ i ∈ P₁, amt (y i) = 4 * (sq a).toNat * ∑ i ∈ S, amt (x i) := by rw [s1]; simp only [y1]; rw [← Finset.mul_sum]
  have p2 : ∑ i ∈ P₂, amt (y i) = 4 * (sq b).toNat * ∑ i ∈ S, amt (x i) := by rw [s2]; simp only [y2]; rw [← Finset.mul_sum]
  have q1 : 0 < ∑ i ∈ P₁, amt (y i) := by rw [p1]; exact Nat.mul_pos (by omega) hS
  have q2 : 0 < ∑ i ∈ P₂, amt (y i) := by rw [p2]; exact Nat.mul_pos (by omega) hS
  have g1 := one' P₁ q1 (lt_of_lt_of_le q2 (Finset.sum_le_sum_of_subset fun i hi => Finset.mem_compl.2 (Finset.disjoint_right.1 dis hi)))
  have g2 := one' P₂ q2 (lt_of_lt_of_le q1 (Finset.sum_le_sum_of_subset fun i hi => Finset.mem_compl.2 (Finset.disjoint_left.1 dis hi)))
  -- spreading is one step
  have mem : ∀ i, i ∈ P₁ ∪ P₂ ↔ fold i ∈ S := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [fold_first, Finset.mem_union]
      constructor
      · rintro (q | q)
        · obtain ⟨p, hp, e⟩ := Finset.mem_map.1 q; exact Fin.castAdd_injective _ _ e ▸ hp
        · obtain ⟨p, _, e⟩ := Finset.mem_map.1 q; have := congrArg Fin.val e; simp at this; have := i.isLt; omega
      · exact fun q => .inl (Finset.mem_map.2 ⟨i, q, rfl⟩)
    · rw [fold_last, Finset.mem_union]
      constructor
      · rintro (q | q)
        · obtain ⟨p, _, e⟩ := Finset.mem_map.1 q; have := congrArg Fin.val e; simp at this; have := p.isLt; omega
        · obtain ⟨p, hp, e⟩ := Finset.mem_map.1 q; exact Fin.natAdd_injective _ _ e ▸ hp
      · exact fun q => .inr (Finset.mem_map.2 ⟨i, q, rfl⟩)
  have wa : Drift.wide n x = among (Fin.castAddEmb n) x := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [wide_at]; exact (among_at (Fin.castAddEmb n) x i).symm
    · rw [wide_new]; exact (among_not (Fin.castAddEmb n) x fun ⟨p, e⟩ => by have := congrArg Fin.val e; simp at this; have := p.isLt; omega).symm
  have g0 := h.group lost (S := P₁ ∪ P₂) (fun P hP i => by rw [mem, mem, srcF P hP i]) (wide_left n x0)
  rw [← hy, wa, h.part_among (Fin.castAddEmb n) x0 (S := S) fun i => by rw [mem]; exact (by rw [show (Fin.castAddEmb n) i = Fin.castAdd n i from rfl, fold_first])] at g0
  have split : part s y (P₁ ∪ P₂) = part s y P₁ + part s y P₂ := Finset.sum_union dis
  have tl := yl S
  rw [← s1 fun i => (y i).length, ← s2 fun i => (y i).length] at tl
  have A1 : (A : ℝ) ≠ 0 := by positivity
  have T1 : (T : ℝ) ≠ 0 := by positivity
  have F1 : (F.length : ℝ) ≠ 0 := by positivity
  have t1 : (((∑ i ∈ P₁, amt (y i) : ℕ) : ℝ) / ((200 * A * A : ℕ) : ℝ)) + (((∑ i ∈ P₂, amt (y i) : ℕ) : ℝ) / ((200 * A * A : ℕ) : ℝ)) = ((∑ i ∈ S, amt (x i) : ℕ) : ℝ) / (A : ℝ) := by
    rw [← add_div, ← Nat.cast_add, p1, p2, ← add_mul, ← mul_add, ab']; push_cast; field_simp; ring
  have t2 : (((∑ i ∈ P₁, (y i).length : ℕ) : ℝ) / ((F.length * T : ℕ) : ℝ)) + (((∑ i ∈ P₂, (y i).length : ℕ) : ℝ) / ((F.length * T : ℕ) : ℝ)) = ((∑ i ∈ S, (x i).length : ℕ) : ℝ) / (T : ℝ) := by
    rw [← add_div, ← Nat.cast_add, tl]; push_cast; field_simp
  rw [← t1, ← t2]; rw [split] at g0
  rw [abs_le] at g0 g1 g2 ⊢
  constructor <;> linarith [g0.1, g0.2, g1.1, g1.2, g2.1, g2.2]
end Near

/-! ## 5. One experiment, and all the rest -/

theorem share_of {x : Runs n} (c : Fin n) : shares x c = (amt (x c) : ℝ) / ((∑ i, amt (x i) : ℕ) : ℝ) := by
  unfold shares; simp only [amt_is]; rw [← Finset.mul_sum, ← Nat.cast_sum]; exact mul_div_mul_left _ _ two_ne_zero

/-- one moment goes in at `d`, passes the mirror of `d` and `e`, and passes it again backwards -/
abbrev thereAndBack {m : ℕ} (d e : Fin m) : Runs m := allOf ((splitter d e).map Doing.back) (allOf (splitter d e) (put_in d))
theorem back_left {m : ℕ} (d e : Fin m) : NotAll (thereAndBack d e) := by
  refine still_there ?_ (still_there (Back.splitter_lossless d e) (put_in_left d))
  refine nothing_lost (N := 2) (by norm_num) fun z => ?_
  funext i
  simp [splitter, sums, Doing.back, one_back, I_pow_three]
  linear_combination (-z i) * I_mul_I

namespace Near
variable {s : ∀ n, Runs n → Fin n → ℝ} {η : ℝ} (h : Near s η)
include h

/-- from the groups that come to something to every single place -/
theorem each_place {x : Runs n} (x0 : NotAll x) {u δ : ℝ} (near : ∀ S : Finset (Fin n), 0 < ∑ i ∈ S, amt (x i) →
      |part s x S - (u * (((∑ i ∈ S, amt (x i) : ℕ) : ℝ) / ((∑ i, amt (x i) : ℕ) : ℝ)) + (1 - u) * (((∑ i ∈ S, (x i).length : ℕ) : ℝ) / ((∑ i, (x i).length : ℕ) : ℝ)))| ≤ δ) (c : Fin n) : |s n x c - partly u x c| ≤ δ := by
  classical
  obtain ⟨k, hk⟩ := id x0
  have A0 : 0 < ∑ i, amt (x i) := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero fun e => hk (amt_zero.1 e)⟩
  have T0 : 0 < ∑ i, (x i).length := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, List.length_pos_iff.2 fun e => hk (by rw [e]; simp [comesTo])⟩
  have p1 : part s x {c} = s n x c := Finset.sum_singleton _ _
  have f : partly u x c = u * ((amt (x c) : ℝ) / ((∑ i, amt (x i) : ℕ) : ℝ)) + (1 - u) * (((x c).length : ℝ) / ((∑ i, (x i).length : ℕ) : ℝ)) := by unfold partly balls; rw [share_of]; ring
  by_cases a : 0 < amt (x c)
  · have := near {c} (by rw [Finset.sum_singleton]; exact a)
    rwa [p1, Finset.sum_singleton, Finset.sum_singleton, ← f] at this
  · have a' : amt (x c) = 0 := by omega
    have c1 := Finset.sum_add_sum_compl {c} fun i => amt (x i); have c2 := Finset.sum_add_sum_compl {c} fun i => (x i).length
    rw [Finset.sum_singleton] at c1 c2
    have := near {c}ᶜ (by omega)
    rw [h.part_rest x0, p1, show ∑ i ∈ ({c} : Finset (Fin n))ᶜ, amt (x i) = ∑ i, amt (x i) by omega] at this
    have c2' : ((∑ i ∈ ({c} : Finset (Fin n))ᶜ, (x i).length : ℕ) : ℝ) = ((∑ i, (x i).length : ℕ) : ℝ) - (x c).length := by rw [← c2]; push_cast; ring
    have A1 : ((∑ i, amt (x i) : ℕ) : ℝ) ≠ 0 := by positivity
    have T1 : ((∑ i, (x i).length : ℕ) : ℝ) ≠ 0 := by positivity
    rw [c2', div_self A1, sub_div, div_self T1] at this
    rw [f, a', abs_sub_comm]
    refine le_trans (le_of_eq ?_) this
    congr 1; push_cast; ring

/-- **for any two runs there is one number, and the shares of both are near what it says** -/
theorem one_for_two {m : ℕ} {x : Runs n} {r : Runs m} (x0 : NotAll x) (r0 : NotAll r) : ∃ u : ℝ, (∀ c, |s n x c - partly u x c| ≤ 17 * η) ∧ ∀ c, |s m r c - partly u r c| ≤ 17 * η := by
  classical
  obtain ⟨L, L0, hx⟩ := h.near_the_line x0
  obtain ⟨L', L0', hr⟩ := h.near_the_line r0
  have pos : ∀ {k : ℕ} {z : Runs k}, NotAll z → 0 < ∑ i, amt (z i) ∧ 0 < ∑ i, (z i).length := fun {k z} ⟨i, hi⟩ =>
    ⟨Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero fun e => hi (amt_zero.1 e)⟩,
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, List.length_pos_iff.2 fun e => hi (by rw [e]; simp [comesTo])⟩⟩
  obtain ⟨A0, T0⟩ := pos x0; obtain ⟨A0', T0'⟩ := pos r0
  obtain ⟨A, hA⟩ : ∃ a, a = ∑ i, amt (x i) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ a, a = ∑ i, (x i).length := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ a, a = ∑ i, amt (r i) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ a, a = ∑ i, (r i).length := ⟨_, rfl⟩
  rw [← hA] at A0; rw [← hT] at T0; rw [← hA'] at A0'; rw [← hT'] at T0'
  obtain ⟨K, hK⟩ : ∃ K, K = 800 * (A * A) * (A' * A') := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = (L * T) * (L' * T') := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have KW : K ≤ K * W := Nat.le_mul_of_pos_right _ W0
  have half : K = 2 * (400 * (A * A) * (A' * A')) := by rw [hK]; ring
  obtain ⟨D, hD⟩ : ∃ D, D = K * W - 400 * (A * A) * (A' * A') := ⟨_, rfl⟩
  have KD : K + 2 * D = 2 * (K * W) := by omega
  obtain ⟨u, line⟩ := h.the_line (K := K) (D := D) K0
  have m1 : K ≤ K * (L' * T') := Nat.le_mul_of_pos_right _ (by positivity)
  have m2 : K ≤ K * (L * T) := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨u, h.each_place x0 (hx (σ := A') (μ := K * (L' * T')) A0' (by positivity) (by rw [← hA, hK]; ring) (by rw [KD, ← hT, hW]; ring) (by omega) line),
    h.each_place r0 (hr (σ := A) (μ := K * (L * T)) A0 (by positivity) (by rw [← hA', hK]; ring) (by rw [KD, ← hT', hW]; ring) (by omega) line)⟩

/-- **One experiment tells of all.** Let what's done to one of two be noticed at the other by no more than `η`. Let one moment, passed there and back through one mirror, be found where it went in a part `p` of the times.
Then for every run, however long, and any number of places, how often it's found at each is `2p - 1` parts the squares and the rest its part of the moments, give or take `51 η` -/
theorem one_experiment {m : ℕ} {d e : Fin m} (de : d ≠ e) {x : Runs n} (x0 : NotAll x) (c : Fin n) : |s n x c - partly (2 * s m (thereAndBack d e) d - 1) x c| ≤ 51 * η := by
  obtain ⟨u, hx, hr⟩ := h.one_for_two x0 (back_left d e)
  have a := hr d; rw [(a_part_only de u).1] at a
  have b := hx c
  have q : partly u x c - partly (2 * s m (thereAndBack d e) d - 1) x c = (u - (2 * s m (thereAndBack d e) d - 1)) * (shares x c - balls x c) := by unfold partly; ring
  have sb : |shares x c - balls x c| ≤ 1 := by
    have s0 : 0 ≤ shares x c := by rw [share_of]; positivity
    have b0 : 0 ≤ balls x c := by unfold balls; positivity
    have s1 : shares x c ≤ 1 := by rw [share_of]; exact div_le_one_of_le₀ (by exact_mod_cast Finset.single_le_sum (f := fun i => amt (x i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)) (by positivity)
    have b1 : balls x c ≤ 1 := by unfold balls; exact div_le_one_of_le₀ (by exact_mod_cast Finset.single_le_sum (f := fun i => (x i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)) (by positivity)
    rw [abs_le]; constructor <;> linarith
  have k : |u - (2 * s m (thereAndBack d e) d - 1)| ≤ 34 * η := by rw [abs_le] at a ⊢; constructor <;> linarith [a.1, a.2]
  have k' : |partly u x c - partly (2 * s m (thereAndBack d e) d - 1) x c| ≤ 34 * η := by
    rw [q, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) sb).trans k
  have := abs_sub_le (s n x c) (partly u x c) (partly (2 * s m (thereAndBack d e) d - 1) x c)
  linarith

/-- **Both nearly, and it's nearly the squares.** No share of any run is off by more than `2 (1 - p) + 51 η`. The run may be as long as one likes, and have as many places -/
theorem both_nearly {m : ℕ} {d e : Fin m} (de : d ≠ e) {x : Runs n} (x0 : NotAll x) (c : Fin n) : |s n x c - shares x c| ≤ 2 * |1 - s m (thereAndBack d e) d| + 51 * η := by
  have a := h.one_experiment de x0 c
  have q : partly (2 * s m (thereAndBack d e) d - 1) x c - shares x c = 2 * (1 - s m (thereAndBack d e) d) * (balls x c - shares x c) := by unfold partly; ring
  have sb : |balls x c - shares x c| ≤ 1 := by
    have s0 : 0 ≤ shares x c := by rw [share_of]; positivity
    have b0 : 0 ≤ balls x c := by unfold balls; positivity
    have s1 : shares x c ≤ 1 := by rw [share_of]; exact div_le_one_of_le₀ (by exact_mod_cast Finset.single_le_sum (f := fun i => amt (x i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)) (by positivity)
    have b1 : balls x c ≤ 1 := by unfold balls; exact div_le_one_of_le₀ (by exact_mod_cast Finset.single_le_sum (f := fun i => (x i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)) (by positivity)
    rw [abs_le]; constructor <;> linarith
  have k : |partly (2 * s m (thereAndBack d e) d - 1) x c - shares x c| ≤ 2 * |1 - s m (thereAndBack d e) d| := by
    rw [q, abs_mul, abs_mul, abs_two]; exact mul_le_of_le_one_right (by positivity) sb
  have := abs_sub_le (s n x c) (partly (2 * s m (thereAndBack d e) d - 1) x c) (shares x c)
  linarith
end Near

/-- nothing noticed at all is the case of nought -/
theorem exactly {s : ∀ n, Runs n → Fin n → ℝ} (one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1) (same : SameRun s) (apart : ∀ n, ApartW (a := n) (b := 2) (s (n * 2))) : Near s 0 :=
  ⟨one, same, fun n F lost y y0 j => by rw [apart n F lost y y0 j, sub_self, abs_zero]⟩

/-- **One experiment settles it.** If nothing done to one of two is noticed at the other, and one moment, passed there and back through one mirror, is always found where it went in, then every run goes by the squares -/
theorem settled_by_one {s : ∀ n, Runs n → Fin n → ℝ} (one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1) (same : SameRun s) (apart : ∀ n, ApartW (a := n) (b := 2) (s (n * 2)))
    {m : ℕ} {d e : Fin m} (de : d ≠ e) (out : s m (thereAndBack d e) d = 1) {x : Runs n} (x0 : NotAll x) (c : Fin n) : s n x c = shares x c := by
  have := (exactly one same apart).both_nearly de x0 c
  rw [out, sub_self, abs_zero, mul_zero, mul_zero, add_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ## 6. "Nearly" can be met, and by a rule that isn't the squares -/

/-- the squares, but for a part `ε` of the times by fourth powers -/
noncomputable def mostly (ε : ℝ) (n : ℕ) (x : Runs n) (c : Fin n) : ℝ := (1 - ε) * shares x c + ε * ((amt (x c) : ℝ) ^ 2 / ∑ i, (amt (x i) : ℝ) ^ 2)

/-- **that rule is noticed at the other by no more than `ε`.** So there is something that the theorem speaks of, and it's not the squares themselves -/
theorem mostly_near {ε : ℝ} (ε0 : 0 ≤ ε) : Near (mostly ε) ε := by
  classical
  have pos : ∀ {n : ℕ} {x : Runs n}, NotAll x → 0 < ∑ i, (amt (x i) : ℝ) ^ 2 := fun {n x} ⟨i, hi⟩ =>
    Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i, by have : 0 < amt (x i) := Nat.pos_of_ne_zero fun e => hi (amt_zero.1 e); positivity⟩
  refine ⟨fun n x x0 => ?_, fun {n N} e x x0 c => ?_, fun n F lost y y0 j => ?_⟩
  · unfold mostly; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Back.squares_found.one x x0, ← Finset.sum_div, div_self (pos x0).ne']; ring
  · have f : ∀ g : ℕ → ℝ, g 0 = 0 → ∑ i, g (amt (among e x i)) = ∑ i, g (amt (x i)) := fun g g0 =>
      over_group e (S := Finset.univ) (G := Finset.univ) (fun i => by simp) (fun i => by rw [among_at]) fun i hi => by rw [among_not e x hi, amt_nil, g0]
    unfold mostly
    rw [share_of, share_of, among_at, f (fun a => (a : ℝ) ^ 2) (by simp), show ((∑ i, amt (among e x i) : ℕ) : ℝ) = ((∑ i, amt (x i) : ℕ) : ℝ) by push_cast; exact f (fun a => (a : ℝ)) (by simp)]
  · obtain ⟨q, hq⟩ : ∃ q : Runs (n * 2) → ℝ, ∀ z, q z = ∑ i : Fin n, (amt (z (two i j)) : ℝ) ^ 2 / ∑ i, (amt (z i) : ℝ) ^ 2 := ⟨_, fun _ => rfl⟩
    have at' : ∀ z, atSecond (a := n) (b := 2) (mostly ε (n * 2)) z j = (1 - ε) * atSecond (a := n) (b := 2) shares z j + ε * q z := fun z => by
      unfold atSecond mostly; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq]
    have q01 : ∀ z, 0 ≤ q z ∧ q z ≤ 1 := fun z => by
      rw [hq, ← Finset.sum_div]
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      rw [all_pairs (fun i => (amt (z i) : ℝ) ^ 2)]
      exact Finset.single_le_sum (f := fun j => ∑ i, (amt (z (two (a := n) (b := 2) i j)) : ℝ) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    rw [at', at', the_squares_have_both.1 F lost y j, show ∀ a b c d : ℝ, a * b + c * d - (a * b + c * q y) = c * (d - q y) from fun _ _ _ _ => by ring, abs_mul, abs_of_nonneg ε0]
    refine mul_le_of_le_one_right ε0 ?_
    have a := q01 (allOf (F.map (toFirst 2)) y); have b := q01 y
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

end Minimal.Stages.Own.Two.Nearly
#print axioms Minimal.Stages.Own.Two.Nearly.Near.group
#print axioms Minimal.Stages.Own.Two.Nearly.Near.compare
#print axioms Minimal.Stages.Own.Two.Nearly.Near.near_the_line
#print axioms Minimal.Stages.Own.Two.Nearly.Near.one_experiment
#print axioms Minimal.Stages.Own.Two.Nearly.Near.both_nearly
#print axioms Minimal.Stages.Own.Two.Nearly.mostly_near
#print axioms Minimal.Stages.Own.Two.Nearly.settled_by_one
