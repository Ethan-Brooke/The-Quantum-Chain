/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneDemandIsEnough

/-!
# What is done to one of two systems leaves no trace at the other

What is done to the first system does the same whatever the second's place is (`toFirst`), and the other way round (`toSecond`).

1. Which of the two is done first makes no difference (`whoever_is_first`). This takes only that whole moments may change places.
2. What is done to the first, if nothing is lost, doesn't change how often the second is found at each of its places, whatever is asked of the second (`no_trace_at_the_other`, `whatever_is_asked`). This is not assumed. It follows from the four conditions of `NoTrace` for the two together.
3. Nor does it if the first is asked, and there is a record of the answer, as long as one isn't told it (`asked_and_not_told`).
4. This is said of how often, and not of each single time. For one state and two questions at each system, no set of cases in which each one's answer is settled whatever is asked of the other gives the right shares (`not_each_by_itself`). This is a form of Bell's theorem.
5. A rule by the fourth power would tell (`the_fourth_power_would_tell`).
6. That there must be at least a place for each pair follows, if one can ask both where they are at once (`a_place_for_each_pair`).

*Words.* Two systems together are one system with a *place* for each pair of places, one of the first's and one of the second's. That is assumed here. In the paper it is the theorem on tensor products, for systems that are contained in a larger one. The other words are those of `WhatIsDoneElsewhere`.

*References.* G. C. Ghirardi, A. Rimini, T. Weber, *A general argument against superluminal transmission through the quantum mechanical measurement process*, Lett. Nuovo Cimento 27 (1980) 293. J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to test local hidden-variable theories*, Phys. Rev. Lett. 23 (1969) 880.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two
open Simple (turn val)
variable {a b : ℕ}

/-! ## 1. Two together -/

/-- the place of the two together: the first at `i` and the second at `j` -/
def two (i : Fin a) (j : Fin b) : Fin (a * b) := finProdFinEquiv (i, j)
def firstOf (s : Fin (a * b)) : Fin a := (finProdFinEquiv.symm s).1
def secondOf (s : Fin (a * b)) : Fin b := (finProdFinEquiv.symm s).2
@[simp] theorem first_two (i : Fin a) (j : Fin b) : firstOf (two i j) = i := by simp [firstOf, two]
@[simp] theorem second_two (i : Fin a) (j : Fin b) : secondOf (two i j) = j := by simp [secondOf, two]
@[simp] theorem two_of (s : Fin (a * b)) : two (firstOf s) (secondOf s) = s := finProdFinEquiv.apply_symm_apply s
theorem all_pairs {M : Type*} [AddCommMonoid M] (f : Fin (a * b) → M) : ∑ s, f s = ∑ j, ∑ i, f (two i j) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]; rfl

/-- **done to the first alone:** the same, whatever the second's place is -/
def toFirst (b : ℕ) (P : Doing a) : Doing (a * b) :=
  ⟨⟨fun s => two (P.src (firstOf s)) (secondOf s), fun s => two (P.src.symm (firstOf s)) (secondOf s), fun s => by simp, fun s => by simp⟩, fun s => P.steps (firstOf s)⟩
/-- **done to the second alone** -/
def toSecond (a : ℕ) (P : Doing b) : Doing (a * b) :=
  ⟨⟨fun s => two (firstOf s) (P.src (secondOf s)), fun s => two (firstOf s) (P.src.symm (secondOf s)), fun s => by simp, fun s => by simp⟩, fun s => P.steps (secondOf s)⟩

/-- the moments of the first, if the second is at `j` -/
def column (x : Runs (a * b)) (j : Fin b) : Runs a := fun i => x (two i j)
def row (x : Runs (a * b)) (i : Fin a) : Runs b := fun j => x (two i j)
theorem first_does (F : List (Doing a)) (x : Runs (a * b)) (i : Fin a) (j : Fin b) : allOf (F.map (toFirst b)) x (two i j) = allOf F (column x j) i := by
  simp [allOf, List.flatMap_map, toFirst, column]
theorem second_does (F : List (Doing b)) (x : Runs (a * b)) (i : Fin a) (j : Fin b) : allOf (F.map (toSecond a)) x (two i j) = allOf F (row x i) j := by
  simp [allOf, List.flatMap_map, toSecond, row]
theorem first_back (P : Doing a) : (toFirst b P).back = toFirst b P.back := by
  simp only [Doing.back, toFirst]; congr 1
  funext s; simp
theorem second_back (P : Doing b) : (toSecond a P).back = toSecond a P.back := by
  simp only [Doing.back, toSecond]; congr 1
  funext s; simp

/-- if nothing is lost of the one, nothing is lost of the two -/
theorem first_loses_nothing {F : List (Doing a)} (hF : NothingLost F) : NothingLost (F.map (toFirst b)) := by
  obtain ⟨N, N0, h⟩ := hF
  refine ⟨N, N0, fun x s => ?_⟩
  have e : (F.map (toFirst b)).map Doing.back = (F.map Doing.back).map (toFirst b) := by simp [first_back]
  rw [← two_of s, e, first_does]
  have c : column (allOf (F.map (toFirst b)) x) (secondOf s) = allOf F (column x (secondOf s)) := funext fun i => first_does F x i _
  rw [c, h]; rfl
theorem second_loses_nothing {F : List (Doing b)} (hF : NothingLost F) : NothingLost (F.map (toSecond a)) := by
  obtain ⟨N, N0, h⟩ := hF
  refine ⟨N, N0, fun x s => ?_⟩
  have e : (F.map (toSecond a)).map Doing.back = (F.map Doing.back).map (toSecond a) := by simp [second_back]
  rw [← two_of s, e, second_does]
  have c : row (allOf (F.map (toSecond a)) x) (firstOf s) = allOf F (row x (firstOf s)) := funext fun j => second_does F x _ j
  rw [c, h]; rfl

/-! ## 2. No trace at the other -/

variable {q : Runs (a * b) → Fin (a * b) → ℝ}

/-- **Whoever is first.** To do something to the first and then to the second comes to the same as the other way round -/
theorem whoever_is_first (h : NoTrace q) (F : List (Doing a)) (K : List (Doing b)) (x : Runs (a * b)) :
    q (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) x)) = q (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) x)) := by
  refine h.order _ _ fun s => ?_
  rw [← two_of s, second_does, first_does]
  have l : allOf K (row (allOf (F.map (toFirst b)) x) (firstOf s)) (secondOf s) = K.flatMap fun P => F.flatMap fun Q => (x (two (Q.src (firstOf s)) (P.src (secondOf s)))).map turn^[P.steps (secondOf s) + Q.steps (firstOf s)] := by
    unfold allOf; refine List.flatMap_congr fun P _ => ?_
    show (allOf (F.map (toFirst b)) x (two (firstOf s) (P.src (secondOf s)))).map _ = _
    rw [first_does]; simp only [allOf, List.map_flatMap, List.map_map, Function.iterate_add, column]
  have r : allOf F (column (allOf (K.map (toSecond a)) x) (secondOf s)) (firstOf s) = F.flatMap fun Q => K.flatMap fun P => (x (two (Q.src (firstOf s)) (P.src (secondOf s)))).map turn^[P.steps (secondOf s) + Q.steps (firstOf s)] := by
    unfold allOf; refine List.flatMap_congr fun Q _ => ?_
    show (allOf (K.map (toSecond a)) x (two (Q.src (firstOf s)) (secondOf s))).map _ = _
    rw [second_does]; simp only [allOf, List.map_flatMap, List.map_map, row]
    refine List.flatMap_congr fun P _ => ?_
    rw [add_comm, Function.iterate_add]
  rw [l, r, ← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_bind]
  exact Multiset.bind_bind _ _

/-- **how often the second is found at `j`,** wherever the first is -/
noncomputable def atSecond (q : Runs (a * b) → Fin (a * b) → ℝ) (x : Runs (a * b)) (j : Fin b) : ℝ := ∑ i, q x (two i j)
/-- the squares there -/
noncomputable def sizeAt (x : Runs (a * b)) (j : Fin b) : ℝ := ∑ i, normSq (amp x (two i j))

theorem in_all_sizes (x : Runs (a * b)) : ∑ s, normSq (amp x s) = ∑ j, sizeAt x j := all_pairs _
theorem found_as_the_squares (h : NoTrace q) (four : 4 ≤ a * b) {x : Runs (a * b)} (x0 : NotAll x) (s : Fin (a * b)) : q x s = normSq (amp x s) / ∑ s, normSq (amp x s) := by
  obtain ⟨s₀, h0⟩ := x0; rw [h.the_squares four x h0 s]; rfl
theorem second_is (h : NoTrace q) (four : 4 ≤ a * b) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) : atSecond q x j = sizeAt x j / ∑ j, sizeAt x j := by
  unfold atSecond; rw [Finset.sum_congr rfl fun i _ => found_as_the_squares h four x0 _, ← Finset.sum_div, in_all_sizes]; rfl
theorem size_done {F : List (Doing a)} {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (x : Runs (a * b)) (j : Fin b) :
    sizeAt (allOf (F.map (toFirst b)) x) j = N * sizeAt x j := by
  have := whole hN (column x j)
  simp only [sizeAt, amp, first_does]; exact this
theorem still_there {n : ℕ} {F : List (Doing n)} (hF : NothingLost F) {x : Runs n} (x0 : NotAll x) : NotAll (allOf F x) := by
  obtain ⟨N, N0, hN⟩ := hF
  have w := whole hN x
  have p := size_pos x0
  by_contra no
  have z : ∀ s, comesTo (allOf F x s) = 0 := fun s => by by_contra e; exact no ⟨s, e⟩
  simp only [z, map_zero, Finset.sum_const_zero] at w
  have : (0 : ℝ) < N * ∑ s, normSq (comesTo (x s)) := mul_pos (by exact_mod_cast N0) p
  linarith

/-- **What is done to one leaves no trace at the other.** If nothing is lost in it, the second is found at each of its places as often as before -/
theorem no_trace_at_the_other (h : NoTrace q) (four : 4 ≤ a * b) {F : List (Doing a)} (hF : NothingLost F) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) :
    atSecond q (allOf (F.map (toFirst b)) x) j = atSecond q x j := by
  obtain ⟨N, N0, hN⟩ := id hF
  rw [second_is h four (still_there (first_loses_nothing hF) x0), second_is h four x0]
  simp only [size_done hN, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by exact_mod_cast N0.ne')

/-- **Whatever is asked of the second:** do something to it that loses nothing, and look at which of its places it is. What was done to the first makes no difference, whether it was done before or after -/
theorem whatever_is_asked (h : NoTrace q) (four : 4 ≤ a * b) {F : List (Doing a)} (hF : NothingLost F) {K : List (Doing b)} (hK : NothingLost K) {x : Runs (a * b)} (x0 : NotAll x) (j : Fin b) :
    atSecond q (allOf (K.map (toSecond a)) (allOf (F.map (toFirst b)) x)) j = atSecond q (allOf (K.map (toSecond a)) x) j ∧
    atSecond q (allOf (F.map (toFirst b)) (allOf (K.map (toSecond a)) x)) j = atSecond q (allOf (K.map (toSecond a)) x) j := by
  have k := no_trace_at_the_other h four hF (still_there (second_loses_nothing (a := a) hK) x0) j
  exact ⟨by rw [← k]; unfold atSecond; rw [whoever_is_first h], k⟩

/-! ## 3. The first is asked, and one isn't told -/
section Asked
variable {m m' : ℕ} {Γ T : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T]

/-- the group is said of the first alone: the answer `γ i` if it is at `i` -/
def byFirst (b : ℕ) (γ : Fin a → Γ) : Fin (a * b) → Γ := fun s => γ (firstOf s)
theorem spread_none {n : ℕ} (z : Fin n → ℂ) : spread 0 z = z := by
  funext s; exact Fin.append_left z _ s

/-- a question put to the second alone: do something to it that loses nothing, look at which of its places it is, and read the answer off -/
def askSecond (a : ℕ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) : Asking (a * b) 0 T :=
  ⟨K.map (toSecond a), second_loses_nothing hK, fun s => ans (secondOf (a := a) (b := b) s)⟩

omit [Fintype T] in
/-- for a question put to the second alone, the groups of the first add up -/
theorem groups_add (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) (γ : Fin a → Γ) (z : Fin (a * b) → ℂ) (t : T) :
    ∑ g, (askSecond a K hK ans).weight (onlyAt (byFirst b γ) g z) t = (askSecond a K hK ans).weight z t := by
  unfold Asking.weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [spread_none]
  have row : ∀ z : Fin (a * b) → ℂ, sums (K.map (toSecond a)) z s = sums K (fun j => z (two (firstOf s) j)) (secondOf s) := fun z => by simp [sums, toSecond, Function.comp_def]
  change ∑ g, normSq (sums (K.map (toSecond a)) (onlyAt (byFirst b γ) g z) s) = normSq (sums (K.map (toSecond a)) z s)
  simp only [row]
  rw [Finset.sum_eq_single (γ (firstOf s))]
  · congr 2; funext j; simp [onlyAt, byFirst]
  · intro g _ ne
    have : (fun j => onlyAt (byFirst b γ) g z (two (firstOf s) j)) = (0 : ℂ) • fun _ => 0 := by funext j; simp [onlyAt, byFirst, Ne.symm ne]
    rw [this, sums_smul, zero_mul, map_zero]
  · simp

/-- **Asked, and not told.** Let the first be asked in which group of its places it is, and let there be a record that settles only what it shows. Then ask the second anything. All the first's answers together, the second's answers come as often as if nobody had asked the first -/
theorem asked_and_not_told {q : Runs (a * b + m) → Fin (a * b + m) → ℝ} {q' : Runs (a * b + 0) → Fin (a * b + 0) → ℝ} (h : NoTrace q) (h' : NoTrace q') (four : 4 ≤ a * b)
    (γ : Fin a → Γ) (K : List (Doing b)) (hK : NothingLost K) (ans : Fin b → T) {A : Asking (a * b) m (Γ × T)}
    (only : OnlyWhatItShows q q' (byFirst b γ) A (askSecond a K hK ans)) {x : Runs (a * b)} (x0 : NotAll x) (t : T) :
    ∑ g, A.share q x (g, t) = (askSecond a K hK ans).share q' x t := by
  have f1 : 4 ≤ a * b + m := le_add_right four
  have f2 : 4 ≤ a * b + 0 := four
  obtain ⟨N, N0, -, hs⟩ := (askSecond a K hK ans).share_is h' f2
  have N0' : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have X := (size_pos x0).ne'
  have term : ∀ g, A.share q x (g, t) = (askSecond a K hK ans).weight (onlyAt (byFirst b γ) g (amp x)) t / (N * ∑ s, normSq (amp x s)) := fun g => by
    rw [from_one_demand h f1 h' f2 only x0, alone_is h f1 _ x0, ← amp_kept]
    by_cases k : NotAll (kept (byFirst b γ) g x)
    · have Y := (size_pos k).ne'
      rw [hs _ k]; field_simp
    · rw [not_all k, Asking.weight_zero]; simp
  rw [Finset.sum_congr rfl fun g _ => term g, ← Finset.sum_div, groups_add, hs x x0]
end Asked

/-! ## 4. How often, and not each single time -/

/-- both at the same place, one moment each way -/
def alikeState : Runs (2 * 2) := fun s => if firstOf s = secondOf s then [(true, true)] else []
/-- the first is asked `K`, and the second `L`: the tables of what is done before one looks -/
def asked (K L : Fin 2 → Fin 2 → G) : Runs (2 * 2) := allOf ((pattern L).map (toSecond 2)) (allOf ((pattern K).map (toFirst 2)) alikeState)
/-- what the pair of places comes to, in whole numbers -/
def meet (K L : Fin 2 → Fin 2 → G) (i j : Fin 2) : G := ∑ k, L j k * K i k

theorem asked_comes (K L : Fin 2 → Fin 2 → G) (i j : Fin 2) : amp (asked K L) (two i j) = 4 * (1 + I) * num (meet K L i j) := by
  have one : ∀ i k : Fin 2, comesTo (alikeState (two i k)) = if i = k then 1 + I else 0 := fun i k => by
    by_cases e : i = k <;> simp [alikeState, e, comesTo, val]
  have r : row (allOf ((pattern K).map (toFirst 2)) alikeState) i = fun k => allOf (pattern K) (column alikeState k) i := funext fun k => first_does _ _ i k
  unfold amp asked
  rw [second_does, r, comesTo_allOf, pattern_does]
  simp only [comesTo_allOf, pattern_does, column, one, meet, num_sum, num_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun i' _ ne => by simp [ne]) (by simp)]; simp only [if_true]; ring

/-- how often the two are found at the same place -/
noncomputable def alike (q : Runs (2 * 2) → Fin (2 * 2) → ℝ) (K L : Fin 2 → Fin 2 → G) : ℝ := ∑ i, q (asked K L) (two i i)
theorem alike_is {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : NoTrace q) (K L : Fin 2 → Fin 2 → G) (w : ∃ i j, meet K L i j ≠ 0) :
    alike q K L = ((∑ i, sq (meet K L i i) : ℤ) : ℝ) / ((∑ j, ∑ i, sq (meet K L i j) : ℤ) : ℝ) := by
  have ns : ∀ i j, normSq (amp (asked K L) (two i j)) = 32 * sq (meet K L i j) := fun i j => by
    rw [asked_comes, normSq_mul, normSq_mul, normSq_num]
    have : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
    have f : normSq 4 = 16 := by simp; norm_num
    rw [this, f]; ring
  have x0 : NotAll (asked K L) := by
    obtain ⟨i, j, ne⟩ := w
    refine ⟨two i j, ?_⟩
    have := asked_comes K L i j
    unfold amp at this; rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) one_I) fun e => ne (num_inj (e.trans num_zero.symm))
  unfold alike
  rw [Finset.sum_congr rfl fun i _ => found_as_the_squares h (by norm_num) x0 _, ← Finset.sum_div, all_pairs]
  simp only [ns, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num)]; push_cast; rfl

/-- two questions to the first: where it is; or a mirror, and then where it is -/
def askFirstOne : Bool → Fin 2 → Fin 2 → G
  | false => ![![1, 0], ![0, 1]]
  | true => ![![1, 1], ![1, -1]]
/-- two questions to the second -/
def askOther : Bool → Fin 2 → Fin 2 → G
  | false => ![![3, 1], ![-1, 3]]
  | true => ![![3, -1], ![1, 3]]
/-- nothing is lost in any of the four -/
theorem they_lose_nothing : (∀ s, NothingLost (pattern (askFirstOne s))) ∧ ∀ s, NothingLost (pattern (askOther s)) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · cases s
    · exact pattern_loses_nothing (N := 1) (by norm_num) (by decide)
    · exact pattern_loses_nothing (N := 2) (by norm_num) (by decide)
  · cases s <;> exact pattern_loses_nothing (N := 10) (by norm_num) (by decide)
/-- **the shares:** alike 9 times in 10, 9 in 10, 8 in 10, and 2 in 10 -/
theorem the_four_shares {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : NoTrace q) :
    alike q (askFirstOne false) (askOther false) = 9 / 10 ∧ alike q (askFirstOne false) (askOther true) = 9 / 10 ∧
    alike q (askFirstOne true) (askOther false) = 8 / 10 ∧ alike q (askFirstOne true) (askOther true) = 2 / 10 := by
  have go : ∀ (K L : Fin 2 → Fin 2 → G) (u v : ℤ), (∃ i j, meet K L i j ≠ 0) → ∑ i, sq (meet K L i i) = u → ∑ j, ∑ i, sq (meet K L i j) = v → alike q K L = (u : ℝ) / v := fun K L u v w e f => by rw [alike_is h K L w, e, f]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [go _ _ 18 20 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 18 20 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 32 40 (by decide) (by decide) (by decide)]; norm_num
  · rw [go _ _ 8 40 (by decide) (by decide) (by decide)]; norm_num

/-- **Not each by itself.** There is no set of cases in which each one's answer is settled whatever is asked of the other, and whose fractions are these shares. If the answers are settled beforehand at all, then in some single case the answer of the one goes by what the other is asked, though no count of answers at the one will ever show it -/
theorem not_each_by_itself {q : Runs (2 * 2) → Fin (2 * 2) → ℝ} (h : NoTrace q) :
    ¬ ∃ (Λ : Type) (_ : Fintype Λ) (f g : Bool → Λ → Fin 2), ∀ s t, ((Finset.univ.filter fun c => f s c = g t c).card : ℝ) / Fintype.card Λ = alike q (askFirstOne s) (askOther t) := by
  rintro ⟨Λ, _, f, g, e⟩
  obtain ⟨a1, a2, a3, a4⟩ := the_four_shares h
  have e1 := (e false false).trans a1
  have e2 := (e false true).trans a2
  have e3 := (e true false).trans a3
  have e4 := (e true true).trans a4
  have c0 : (0 : ℝ) < Fintype.card Λ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Λ) with z | p
    · rw [z] at e1; norm_num at e1
    · exact_mod_cast p
  have count : (Finset.univ.filter fun c => f false c = g false c).card + (Finset.univ.filter fun c => f false c = g true c).card + (Finset.univ.filter fun c => f true c = g false c).card
      ≤ 2 * Fintype.card Λ + (Finset.univ.filter fun c => f true c = g true c).card := by
    have twice : 2 * Fintype.card Λ = ∑ _c : Λ, 2 := by simp [mul_comm]
    rw [twice]; simp only [Finset.card_filter]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    split_ifs with h1 h2 h3 h4 <;> simp_all
  have count' : ((Finset.univ.filter fun c => f false c = g false c).card : ℝ) + (Finset.univ.filter fun c => f false c = g true c).card + (Finset.univ.filter fun c => f true c = g false c).card
      ≤ 2 * Fintype.card Λ + (Finset.univ.filter fun c => f true c = g true c).card := by exact_mod_cast count
  rw [div_eq_iff c0.ne'] at e1 e2 e3 e4
  linarith

/-! ## 5. The fourth power would tell -/

/-- a rule by the fourth power -/
noncomputable def byFourth {n : ℕ} (x : Runs n) (s : Fin n) : ℝ := normSq (comesTo (x s)) ^ 2 / ∑ s, normSq (comesTo (x s)) ^ 2
/-- one moment each way, but never the first at 1 with the second at 2 -/
def threeWays : Runs (2 * 2) := fun s => if firstOf s = 0 ∧ secondOf s = 1 then [] else [(true, true)]
/-- **by the fourth power a mirror at the first would show at the second:** found at its first place 2 times in 3 before, and 8 in 9 after -/
theorem the_fourth_power_would_tell : atSecond byFourth threeWays 0 = 2 / 3 ∧ atSecond byFourth (allOf ((pattern (askFirstOne true)).map (toFirst 2)) threeWays) 0 = 8 / 9 := by
  have one : ∀ i k : Fin 2, comesTo (threeWays (two i k)) = if i = 0 ∧ k = 1 then 0 else 1 + I := fun i k => by
    by_cases e : i = 0 ∧ k = 1 <;> simp [threeWays, e, comesTo, val]
  have done : ∀ i k : Fin 2, comesTo (allOf ((pattern (askFirstOne true)).map (toFirst 2)) threeWays (two i k)) = 2 * ∑ t, num (askFirstOne true i t) * comesTo (threeWays (two t k)) := fun i k => by
    rw [first_does, comesTo_allOf, pattern_does]; rfl
  constructor
  · simp only [atSecond, byFourth, ← Finset.sum_div, all_pairs, one, Fin.sum_univ_two]
    simp [normSq_apply]; norm_num
  · simp only [atSecond, byFourth, ← Finset.sum_div, all_pairs, done, one, Fin.sum_univ_two]
    simp [askFirstOne, num, normSq_apply]; norm_num

/-! ## 6. A place for each pair -/

/-- **What can be told for certain takes places.** If a question put to a raw occupant with `k` places can name each of the cases `D` for certain, each for some run, then there are no more cases than places -/
theorem no_more_cases_than_places {k m : ℕ} {D : Type} [Fintype D] [DecidableEq D] {q : Runs (k + m) → Fin (k + m) → ℝ} (h : NoTrace q) (four : 4 ≤ k + m)
    (A : Asking k m D) (x : D → Runs k) (x0 : ∀ d, NotAll (x d)) (sure : ∀ d, A.share q (x d) d = 1) : Fintype.card D ≤ k := by
  obtain ⟨N, N0, -, hs⟩ := A.share_is h four
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  -- no other answer ever comes
  have none : ∀ d d', d' ≠ d → A.weight (amp (x d)) d' = 0 := fun d d' ne => by
    have pos := mul_pos N0' (size_pos (x0 d))
    have nn : ∀ o, 0 ≤ A.share q (x d) o := fun o => by rw [hs _ (x0 d)]; exact div_nonneg (A.weight_nonneg _ _) pos.le
    have one := A.some_answer h four (x0 d)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), sure d] at one
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => nn o).1 (by linarith) d' (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩)
    rw [hs _ (x0 d), div_eq_zero_iff] at z; exact z.resolve_right pos.ne'
  have some : ∀ d, A.weight (amp (x d)) d ≠ 0 := fun d e => by
    have := sure d; rw [hs _ (x0 d), e, zero_div] at this; exact zero_ne_one this
  let L : Fin (k + m) → (Fin k → ℂ) →ₗ[ℂ] ℂ := fun s =>
    { toFun := fun z => sums A.doings (spread m z) s
      map_add' := fun y z => by rw [spread_add, sums_add]
      map_smul' := fun c z => by rw [spread_smul, sums_smul]; rfl }
  have ind : LinearIndependent ℂ fun d => amp (x d) := by
    refine Fintype.linearIndependent_iff.2 fun g hg d => ?_
    obtain ⟨s, hs', ne⟩ : ∃ s, A.answer s = d ∧ L s (amp (x d)) ≠ 0 := by
      by_contra no; push Not at no
      exact some d (Finset.sum_eq_zero fun s hs' => normSq_eq_zero.2 (no s (Finset.mem_filter.1 hs').2))
    have k0 := congrArg (L s) hg
    rw [map_sum, map_zero, Finset.sum_eq_single d (fun d' _ dd => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => normSq_nonneg _).1 (none d' d (Ne.symm dd)) s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
      rw [map_smul, show L s (amp (x d')) = 0 from normSq_eq_zero.1 this, smul_zero]) (by simp), map_smul, smul_eq_mul] at k0
    exact (mul_eq_zero.1 k0).resolve_right ne
  simpa using ind.fintype_card_le_finrank

/-- **A place for each pair.** Let two together be one raw occupant with `k` places. If one can ask at once where the first is and where the second is, and each pair of answers is certain for some run, then there are at least as many places as pairs. As many places as the two have singly is not enough, but for two and two -/
theorem a_place_for_each_pair {k m : ℕ} {q : Runs (k + m) → Fin (k + m) → ℝ} (h : NoTrace q) (four : 4 ≤ k + m)
    (A : Asking k m (Fin a × Fin b)) (x : Fin a × Fin b → Runs k) (x0 : ∀ d, NotAll (x d)) (sure : ∀ d, A.share q (x d) d = 1) : a * b ≤ k := by
  simpa using no_more_cases_than_places h four A x x0 sure

end Minimal.Stages.Own.Two
#print axioms Minimal.Stages.Own.Two.whoever_is_first
#print axioms Minimal.Stages.Own.Two.no_trace_at_the_other
#print axioms Minimal.Stages.Own.Two.whatever_is_asked
#print axioms Minimal.Stages.Own.Two.asked_and_not_told
#print axioms Minimal.Stages.Own.Two.the_four_shares
#print axioms Minimal.Stages.Own.Two.not_each_by_itself
#print axioms Minimal.Stages.Own.Two.the_fourth_power_would_tell
#print axioms Minimal.Stages.Own.Two.a_place_for_each_pair
