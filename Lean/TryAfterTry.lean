/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import UnlessAllCancels
import Mathlib.Topology.Ultrafilter
import Mathlib.Algebra.BigOperators.Fin

/-!
# How often, in the long run, and what the last answers tell of the next

`UnlessAllCancels` derives the squares for shares, the fractions of repetitions in which a system is found at each place. In an actual series such a fraction changes with every try, and that it settles is not evident. Here the same conditions are said of the series themselves: of tries, one after another, and how often an answer has come so far. *As often* means that the difference goes to nought as the tries go on (`AsOften`). That any share settles is not assumed, and no condition of an apparatus is counted.

1. Each answer comes as often as its square (`how_often`). The same from the paper's four conditions is in `TryAfterTryFour`.
2. If some tries can be taken together as one try of so many systems (`TriesTogether`), every word of answers comes as often as the squares say, multiplied (`every_word`). So the last answers tell nothing of the next (`the_past_tells_nothing`). Two and three places are had as well (`any_answer`).
3. A system that is alike at each of its places is a fair die (`a_raw_die`).
4. The second needs more than the first. A clock keeps all that is said of one try (`a_clock_keeps_them`) and fails at two (`but_not_two_tries`).

*How it is proved.* Along an ultrafilter on the numbers of tries every share settles, and there the squares follow. As this is so for every ultrafilter, the shares themselves settle.

*References.* That nothing before tells of the next answer is the second condition of R. von Mises, *Grundlagen der Wahrscheinlichkeitsrechnung*, Math. Z. 5 (1919) 52, here for a fixed number of answers before. To take all tries as one system goes back to D. Finkelstein (1963) and J. B. Hartle, *Quantum mechanics of individual systems*, Am. J. Phys. 36 (1968) 704.
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Often
open Simple (turn val)

/-! ## 1. How often so far -/

open Classical in
/-- of the first `M` tries, how many had it so, out of `M` -/
noncomputable def far (P : ℕ → Prop) (M : ℕ) : ℝ := (((Finset.range M).filter P).card : ℝ) / M
/-- how often `c` has come -/
noncomputable def part {ι : Type} (x : ℕ → ι) (c : ι) : ℕ → ℝ := far fun j => x j = c
/-- **as often, in the long run:** the difference goes to nought -/
def AsOften (a b : ℕ → ℝ) : Prop := Tendsto (fun M => a M - b M) atTop (𝓝 0)

theorem far_mem (P : ℕ → Prop) (M : ℕ) : far P M ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold far; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  have := Finset.card_filter_le (Finset.range M) P
  rw [Finset.card_range] at this; exact_mod_cast this

/-- what can happen in several ways, one at a time, comes as often as they do together -/
theorem far_sum {κ : Type} [Fintype κ] {P : ℕ → Prop} {Q : κ → ℕ → Prop} (h : ∀ j, P j ↔ ∃ k, Q k j) (one : ∀ j k k', Q k j → Q k' j → k = k') (M : ℕ) : far P M = ∑ k, far (Q k) M := by
  classical
  unfold far
  rw [← Finset.sum_div, ← Nat.cast_sum]; congr 2
  rw [← Finset.card_biUnion fun k _ k' _ ne => Finset.disjoint_left.2 fun j a b => ne (one j k k' (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 b).2)]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, h]; tauto

theorem parts_one {ι : Type} [Fintype ι] (x : ℕ → ι) {M : ℕ} (h : 0 < M) : ∑ c, part x c M = 1 := by
  classical
  have := far_sum (P := fun _ => True) (Q := fun (c : ι) j => x j = c) (fun j => by simp) (fun j k k' a b => a.symm.trans b) M
  unfold part; rw [← this]; unfold far; simp [Nat.pos_iff_ne_zero.1 h]

/-! ### Along an ultrafilter everything settles -/
section along
variable (V : Ultrafilter ℕ)
theorem settles (P : ℕ → Prop) : ∃ q : ℝ, Tendsto (far P) V (𝓝 q) := by
  obtain ⟨q, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds (V.map (far P)) (le_principal_iff.2 (Filter.univ_mem' (f := (V : Filter ℕ)) fun M => far_mem P M))
  exact ⟨q, h⟩
noncomputable def along {ι : Type} (x : ℕ → ι) (c : ι) : ℝ := (settles V fun j => x j = c).choose
theorem along_is {ι : Type} (x : ℕ → ι) (c : ι) : Tendsto (part x c) V (𝓝 (along V x c)) := (settles V fun j => x j = c).choose_spec
variable {V}
theorem along_eq {ι : Type} {x : ℕ → ι} {c : ι} {q : ℝ} (h : Tendsto (part x c) V (𝓝 q)) : along V x c = q := tendsto_nhds_unique (along_is V x c) h
theorem along_same (le : (V : Filter ℕ) ≤ atTop) {ι ι' : Type} {x : ℕ → ι} {y : ℕ → ι'} {c : ι} {d : ι'} (h : AsOften (part x c) (part y d)) : along V x c = along V y d :=
  sub_eq_zero.1 (tendsto_nhds_unique ((along_is V x c).sub (along_is V y d)) (h.mono_left le))
theorem along_one (le : (V : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (x : ℕ → ι) : ∑ c, along V x c = 1 := by
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun c _ => along_is V x c) (tendsto_const_nhds.congr' ?_)
  filter_upwards [le (eventually_gt_atTop 0)] with M h; exact (parts_one x h).symm
end along

/-! ## 2. The readings, said of tries -/

/-- **a world in which tries are made:** whatever the raw run, if not everything cancels, it's found at one place at each try -/
structure World where
  found : ∀ {n : ℕ} (x : Runs n), NotAll x → ℕ → Fin n

/-- **the readings, said of how often so far** -/
structure Readings (W : World) : Prop where
  /-- no trace of order -/
  order : ∀ {n : ℕ} (x y : Runs n) (hx : NotAll x) (hy : NotAll y), (∀ i, (x i).Perm (y i)) → ∀ c, AsOften (part (W.found x hx) c) (part (W.found y hy) c)
  /-- nor of a round more -/
  round : ∀ {n : ℕ} (x : Runs n) (i : Fin n) (hx : NotAll x) (hy : NotAll (Function.update x i (x i ++ cycle))), x i ≠ [] → ∀ c, AsOften (part (W.found _ hy) c) (part (W.found x hx) c)
  /-- never at a place without a moment -/
  nothing : ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) i, x i = [] → ∀ j, W.found x hx j ≠ i
  /-- what's done to one of two leaves no trace at the other -/
  apart : ∀ {a b : ℕ} (F : List (Doing a)), NothingLost F → ∀ (y : Runs (a * b)) (hy : NotAll y) (hz : NotAll (allOf (F.map (toFirst b)) y)) j, AsOften (part (fun m => secondOf (W.found _ hz m)) j) (part (fun m => secondOf (W.found y hy m)) j)
  /-- taking note of where it is doesn't change how often it's found there -/
  noted : ∀ {n : ℕ} (c : Fin n) (x : Runs n) (hx : NotAll x) (hy : NotAll (noting c x)), AsOften (part (fun m => secondOf (a := n) (b := 2) (W.found _ hy m)) 1) (part (W.found x hx) c)

theorem second_far {a b : ℕ} (f : ℕ → Fin (a * b)) (j : Fin b) (M : ℕ) : part (fun m => secondOf (f m)) j M = ∑ i, part f (two i j) M :=
  far_sum (Q := fun i m => f m = two i j) (fun m => ⟨fun h => ⟨firstOf (f m), by rw [← h, two_of]⟩, fun ⟨i, h⟩ => by show secondOf (f m) = j; rw [h, second_two]⟩) (fun m i i' h h' => by have := congrArg firstOf (h.symm.trans h'); rwa [first_two, first_two] at this) M
theorem second_along {V : Ultrafilter ℕ} {a b : ℕ} (f : ℕ → Fin (a * b)) (j : Fin b) : along V (fun m => secondOf (f m)) j = ∑ i, along V f (two i j) :=
  along_eq ((tendsto_finsetSum Finset.univ fun i _ => along_is V f (two i j)).congr fun M => (second_far f j M).symm)

open Classical in
/-- how often along `V`, for every run -/
noncomputable def table (W : World) (V : Ultrafilter ℕ) {n : ℕ} (x : Runs n) (c : Fin n) : ℝ := if h : NotAll x then along V (W.found x h) c else 0
theorem table_is (W : World) (V : Ultrafilter ℕ) {n : ℕ} {x : Runs n} (h : NotAll x) : table W V x = along V (W.found x h) := by funext c; simp [table, h]

/-- each answer comes as often as its square, on four places or more -/
def AsTheSquares (W : World) : Prop := ∀ {n : ℕ}, 4 ≤ n → ∀ (x : Runs n) (hx : NotAll x) (c : Fin n), Tendsto (part (W.found x hx) c) atTop (𝓝 (shares x c))

/-- **How often.** From the readings alone, each answer comes as often as its square, in the long run. No case of any apparatus is counted, and it isn't put in that anything settles -/
theorem how_often {W : World} (R : Readings W) : AsTheSquares W := fun {n} four x hx c => by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  have at2 : ∀ {a b : ℕ} (y : Runs (a * b)) (hy : NotAll y) (j : Fin b), atSecond (table W V) y j = along V (fun m => secondOf (W.found y hy m)) j := fun y hy j => by
    rw [second_along]; unfold atSecond; rw [table_is W V hy]
  have key := the_squares_where_left (s := table W V) (t := table W V)
    (fun F lost y hy j => by rw [at2 _ (still_there (first_loses_nothing lost) hy), at2 y hy]; exact along_same le (R.apart F lost y hy _ j))
    (fun c x hx => by rw [at2 _ (noting_left hx), table_is W V hx]; exact along_same le (R.noted c x hx _))
    (fun x y hx p => by
      have hy : NotAll y := by obtain ⟨i, hi⟩ := hx; exact ⟨i, by rwa [show comesTo (y i) = comesTo (x i) from ((p i).map val).sum_eq.symm]⟩
      rw [table_is W V hx, table_is W V hy]; exact funext fun c => along_same le (R.order x y hx hy p c))
    (fun x i hx hi => by
      have hy : NotAll (Function.update x i (x i ++ cycle)) := by
        obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
        by_cases e : k = i
        · subst e; rwa [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
        · rwa [Function.update_of_ne e]
      rw [table_is W V hx, table_is W V hy]; exact funext fun c => along_same le (R.round x i hx hy hi c))
    (fun x i hx hi => by
      rw [table_is W V hx]; refine along_eq (tendsto_const_nhds.congr fun M => ?_)
      simp [part, far, R.nothing x hx i hi])
    (fun x hx => by rw [table_is W V hx]; exact along_one le _) four hx c
  rw [← key, table_is W V hx]; exact along_is V _ c

/-- **The same way for anything.** Take any questions, each with an answer at each try, and any sentences of the form "these answers to this come as often as those to that". If every table of shares that keeps the sentences gives an answer the share `v`, then it comes as often as that in the long run -/
theorem carries_over {Q : Type} {A : Q → Type} [∀ q, Fintype (A q)] (f : ∀ q, ℕ → A q) (S : Set ((Σ q, Finset (A q)) × (Σ q, Finset (A q))))
    (said : ∀ r ∈ S, AsOften (fun M => ∑ a ∈ r.1.2, part (f r.1.1) a M) (fun M => ∑ a ∈ r.2.2, part (f r.2.1) a M)) {q : Q} {a : A q} {v : ℝ}
    (static : ∀ t : ∀ q, A q → ℝ, (∀ q a, 0 ≤ t q a) → (∀ q, ∑ a, t q a = 1) → (∀ r ∈ S, ∑ a ∈ r.1.2, t r.1.1 a = ∑ a ∈ r.2.2, t r.2.1 a) → t q a = v) : Tendsto (part (f q) a) atTop (𝓝 v) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun V le => ?_
  rw [← static (fun q => along V (f q)) (fun q a => ge_of_tendsto (along_is V (f q) a) (Eventually.of_forall fun M => (far_mem _ M).1)) (fun q => along_one le _) fun r hr =>
    sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_finsetSum r.1.2 fun a _ => along_is V (f r.1.1) a).sub (tendsto_finsetSum r.2.2 fun a _ => along_is V (f r.2.1) a)) ((said r hr).mono_left le))]
  exact along_is V _ a

/-! ## 3. Some tries taken together -/
section Together
variable {n : ℕ}

/-- the tries from the `s`-th on, `k` at a time, each `k` taken as one -/
def together (k s : ℕ) (x : ℕ → Fin n) (b : ℕ) : Fin (n ^ k) := finFunctionFinEquiv fun j : Fin k => x (s + k * b + j)
/-- `y` is the run of `k` occupants, each for itself with the run `x`: what the whole comes to is what each comes to, multiplied -/
def EachForItself (k : ℕ) (x : Runs n) (y : Runs (n ^ k)) : Prop := ∃ C : ℂ, C ≠ 0 ∧ ∀ p : Fin k → Fin n, comesTo (y (finFunctionFinEquiv p)) = C * ∏ j, comesTo (x (p j))
/-- **tries taken together:** `k` tries, each for itself, are one try of the `k` together. So a word of answers comes as often among the tries, `k` at a time, as it's found of the whole -/
def TriesTogether (W : World) : Prop := ∀ {n : ℕ} (x : Runs n) (hx : NotAll x) (k s : ℕ) (y : Runs (n ^ k)) (hy : NotAll y), EachForItself k x y → ∀ p, AsOften (part (W.found y hy) p) (part (together k s (W.found x hx)) p)

theorem num_prod {ι : Type} (S : Finset ι) (f : ι → G) : num (∏ i ∈ S, f i) = ∏ i ∈ S, num (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [num]
  | insert a S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, num_mul, ih]
/-- there is such a run -/
theorem there_is_one (k : ℕ) (x : Runs n) : ∃ y : Runs (n ^ k), EachForItself k x y := by
  let g : Fin n → G := fun i => ⟨((x i).count (true, true) : ℤ) - (x i).count (false, false), ((x i).count (false, true) : ℤ) - (x i).count (true, false)⟩
  have hg : ∀ i, comesTo (x i) = (1 + I) * num (g i) := fun i => by rw [by_counts]; simp only [num, g]
  have ne : ((1 + I : ℂ) ^ k) ≠ 0 := pow_ne_zero _ one_I
  refine ⟨full fun s => ∏ j, g (finFunctionFinEquiv.symm s j), (1 + I) * ((1 + I) ^ k)⁻¹, mul_ne_zero one_I (inv_ne_zero ne), fun p => ?_⟩
  rw [comesTo_full, num_prod]; simp only [Equiv.symm_apply_apply, hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem size_of_all {k : ℕ} (u : Fin n → ℝ) : ∑ p : Fin k → Fin n, ∏ j, u (p j) = (∑ c, u c) ^ k := by
  have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin n))) (fun _ c => u c)
  rw [Fintype.piFinset_univ] at this; rw [← this]; simp
/-- the squares of the whole are the squares of each, multiplied -/
theorem shares_together {k : ℕ} {x : Runs n} {y : Runs (n ^ k)} (h : EachForItself k x y) (p : Fin k → Fin n) : shares y (finFunctionFinEquiv p) = ∏ j, shares x (p j) := by
  obtain ⟨C, C0, hC⟩ := h
  have sq : ∀ p : Fin k → Fin n, normSq (comesTo (y (finFunctionFinEquiv p))) = normSq C * ∏ j, normSq (comesTo (x (p j))) := fun p => by rw [hC, map_mul, map_prod]
  unfold shares
  rw [← Equiv.sum_comp finFunctionFinEquiv, sq, Finset.sum_congr rfl fun p _ => sq p, ← Finset.mul_sum, size_of_all (fun c => normSq (comesTo (x c))), mul_div_mul_left _ _ (fun e => C0 (normSq_eq_zero.1 e)),
    Finset.prod_div_distrib]; simp
theorem left_together {k : ℕ} {x : Runs n} (hx : NotAll x) {y : Runs (n ^ k)} (h : EachForItself k x y) : NotAll y := by
  obtain ⟨C, C0, hC⟩ := h; obtain ⟨i, hi⟩ := hx
  exact ⟨finFunctionFinEquiv fun _ => i, by rw [hC]; exact mul_ne_zero C0 (Finset.prod_ne_zero_iff.2 fun _ _ => hi)⟩

/-- **the tries `k` at a time:** each word of `k` answers comes as often as the squares of its answers, multiplied -/
theorem every_k {W : World} (R : AsTheSquares W) (T : TriesTogether W) {k : ℕ} (four : 4 ≤ n ^ k) (x : Runs n) (hx : NotAll x) (s : ℕ) (p : Fin k → Fin n) :
    Tendsto (part (together k s (W.found x hx)) (finFunctionFinEquiv p)) atTop (𝓝 (∏ j, shares x (p j))) := by
  obtain ⟨y, h⟩ := there_is_one k x
  have a := R four y (left_together hx h) (finFunctionFinEquiv p)
  have b := T x hx k s y (left_together hx h) h (finFunctionFinEquiv p)
  rw [← shares_together h]
  simpa using a.sub b

/-! ### From every start to all tries -/
theorem by_starts (k : ℕ) (P : ℕ → Prop) [DecidablePred P] (B : ℕ) : ((Finset.range (k * B)).filter P).card = ∑ r : Fin k, ((Finset.range B).filter fun b => P (r + k * b)).card := by
  have c : ∀ (m : ℕ) (Q : ℕ → Prop) [DecidablePred Q], ((Finset.range m).filter Q).card = ∑ j ∈ Finset.range m, if Q j then 1 else 0 := fun m Q _ => by rw [Finset.card_filter]
  simp only [c]
  rw [Finset.sum_comm]
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun r => if P (k * B + r) then 1 else 0) k]; simp only [Nat.add_comm (k * B)]
/-- if a thing comes at a rate from each start, `k` at a time, then over all tries it comes at the mean of those rates -/
theorem from_every_start {k : ℕ} (k0 : 0 < k) (P : ℕ → Prop) (q : Fin k → ℝ) (h : ∀ r : Fin k, Tendsto (far fun b => P (r + k * b)) atTop (𝓝 (q r))) : Tendsto (far P) atTop (𝓝 ((∑ r, q r) / k)) := by
  classical
  have kr : (0 : ℝ) < k := by exact_mod_cast k0
  have down : Tendsto (fun M : ℕ => M / k) atTop atTop := Nat.tendsto_div_const_atTop k0.ne'
  have inv : Tendsto (fun M : ℕ => (k : ℝ) / M) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  -- the whole ks among the first M
  have a : Tendsto (fun M : ℕ => ∑ r : Fin k, far (fun b => P (r + k * b)) (M / k)) atTop (𝓝 (∑ r, q r)) := tendsto_finsetSum _ fun r _ => (h r).comp down
  have ratio : Tendsto (fun M : ℕ => ((M / k : ℕ) : ℝ) / M) atTop (𝓝 (1 / k)) := by
    have : Tendsto (fun M : ℕ => 1 / (k : ℝ) - ((M % k : ℕ) : ℝ) / M / k) atTop (𝓝 (1 / k - 0 / k)) := by
      refine tendsto_const_nhds.sub (Tendsto.div_const ?_ _)
      exact squeeze_zero (fun M => by positivity) (fun M => div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt M k0).le) (by positivity)) inv
    rw [zero_div, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M M0
    have Mr : (0 : ℝ) < M := by exact_mod_cast M0
    have e : (M : ℝ) = k * ((M / k : ℕ) : ℝ) + ((M % k : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod M k).symm
    field_simp; linarith
  have main : Tendsto (fun M : ℕ => (((Finset.range (k * (M / k))).filter P).card : ℝ) / M) atTop (𝓝 ((∑ r, q r) / k)) := by
    have := ratio.mul a
    rw [one_div, inv_mul_eq_div] at this
    refine this.congr' ?_
    filter_upwards [down.eventually (eventually_gt_atTop 0)] with M B0
    have Br : ((M / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast B0.ne'
    rw [by_starts]; unfold far; rw [← Finset.sum_div]; push_cast; field_simp
  have rest : Tendsto (fun M : ℕ => far P M - (((Finset.range (k * (M / k))).filter P).card : ℝ) / M) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => ?_) (fun M => ?_) inv
    · unfold far; rw [← sub_div]
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.mul_div_le M k)))
    · unfold far; rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : ((Finset.range M).filter P).card ≤ ((Finset.range (k * (M / k))).filter P).card + k := by
        refine (Finset.card_le_card (t := (Finset.range (k * (M / k))).filter P ∪ Finset.Ico (k * (M / k)) M) fun j hj => ?_).trans ((Finset.card_union_le _ _).trans ?_)
        · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj ⊢
          by_cases e : j < k * (M / k)
          · exact Or.inl ⟨e, hj.2⟩
          · exact Or.inr ⟨by omega, hj.1⟩
        · rw [Nat.card_Ico]; have := Nat.div_add_mod M k; have := Nat.mod_lt M k0; omega
      have : (((Finset.range M).filter P).card : ℝ) ≤ ((Finset.range (k * (M / k))).filter P).card + k := by exact_mod_cast this
      linarith
  simpa using rest.add main

/-- the tries from the `j`-th on have the word `p` -/
def Word {k : ℕ} (x : ℕ → Fin n) (p : Fin k → Fin n) (j : ℕ) : Prop := ∀ i : Fin k, x (j + i) = p i
theorem word_at {k : ℕ} (x : ℕ → Fin n) (p : Fin k → Fin n) (r b : ℕ) : together k r x b = finFunctionFinEquiv p ↔ Word x p (r + k * b) := by
  unfold together Word; rw [finFunctionFinEquiv.apply_eq_iff_eq]; exact funext_iff
/-- **Every word.** Look along the tries, wherever one starts: each word of answers comes as often as the squares of its answers, multiplied -/
theorem every_word {W : World} (R : AsTheSquares W) (T : TriesTogether W) {k : ℕ} (four : 4 ≤ n ^ k) (k0 : 0 < k) (x : Runs n) (hx : NotAll x) (p : Fin k → Fin n) :
    Tendsto (far (Word (W.found x hx) p)) atTop (𝓝 (∏ j, shares x (p j))) := by
  have := from_every_start k0 (Word (W.found x hx) p) (fun _ => ∏ j, shares x (p j)) fun r => by
    have := every_k R T four x hx r p
    unfold part at this; simpa only [word_at] using this
  have kr : (k : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ kr] at this

theorem shares_one {x : Runs n} (hx : NotAll x) : ∑ c, shares x c = 1 := by
  unfold shares; rw [← Finset.sum_div]; exact div_self (size_pos hx).ne'
/-- a word and then any answer: that is the word -/
theorem word_then {k : ℕ} (x : ℕ → Fin n) (p : Fin k → Fin n) (c : Fin n) (j : ℕ) : Word x (Fin.snoc p c : Fin (k + 1) → Fin n) j ↔ Word x p j ∧ x (j + k) = c := by
  unfold Word; rw [Fin.forall_fin_succ']; simp
/-- a word of `k` answers, for two and three places as well: `k + 1` tries do it -/
theorem every_word' {W : World} (R : AsTheSquares W) (T : TriesTogether W) {k : ℕ} (four : 4 ≤ n ^ (k + 1)) (x : Runs n) (hx : NotAll x) (p : Fin k → Fin n) :
    Tendsto (far (Word (W.found x hx) p)) atTop (𝓝 (∏ j, shares x (p j))) := by
  have a := tendsto_finsetSum Finset.univ fun (c : Fin n) _ => every_word R T four k.succ_pos x hx (Fin.snoc p c : Fin (k + 1) → Fin n)
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, shares_one hx, mul_one] at a
  refine a.congr fun M => (far_sum (fun j => ?_) (fun j c c' h h' => ?_) M).symm
  · simp only [word_then, exists_and_left, exists_eq', and_true]
  · rw [word_then] at h h'; exact h.2.symm.trans h'.2
/-- **what it's found at, for two and three places too,** if two tries can be taken together -/
theorem any_answer {W : World} (R : AsTheSquares W) (T : TriesTogether W) (two : 2 ≤ n) (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (part (W.found x hx) c) atTop (𝓝 (shares x c)) := by
  have := every_word' R T (k := 1) (by rw [show 1 + 1 = 2 from rfl, pow_two]; exact Nat.mul_le_mul two two) x hx fun _ => c
  rw [show Word (W.found x hx) (fun _ : Fin 1 => c) = fun j => W.found x hx j = c from funext fun j => by simp [Word]] at this
  simpa [part] using this

/-- **The last answers tell nothing of the next.** Take only the tries that come right after some word of answers. Among them too each answer comes as often as its square -/
theorem the_past_tells_nothing {W : World} (R : AsTheSquares W) (T : TriesTogether W) {k : ℕ} (four : 4 ≤ n ^ (k + 1)) (x : Runs n) (hx : NotAll x) (p : Fin k → Fin n) (some : ∀ j, comesTo (x (p j)) ≠ 0) (c : Fin n) :
    Tendsto (fun M => far (fun j => Word (W.found x hx) p j ∧ W.found x hx (j + k) = c) M / far (Word (W.found x hx) p) M) atTop (𝓝 (shares x c)) := by
  have a := every_word R T four k.succ_pos x hx (Fin.snoc p c : Fin (k + 1) → Fin n)
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at a
  have ne : ∏ j, shares x (p j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => div_ne_zero (fun e => some j (normSq_eq_zero.1 e)) (size_pos hx).ne'
  have := a.div (every_word' R T four x hx p) ne
  rw [mul_div_cancel_left₀ _ ne] at this
  refine this.congr fun M => ?_
  simp only [Pi.div_apply]; congr 2; funext j; exact propext (word_then _ p c j)

/-- **A raw die is fair.** An occupant that comes to as much at each of its places is found at each equally often. So if it says in what order an apparatus goes, each order comes equally often: there what the article assumes of every apparatus is a result -/
theorem a_raw_die {W : World} (R : AsTheSquares W) (four : 4 ≤ n) (x : Runs n) (hx : NotAll x) (alike : ∀ i j, normSq (comesTo (x i)) = normSq (comesTo (x j))) (c : Fin n) : Tendsto (part (W.found x hx) c) atTop (𝓝 (1 / n)) := by
  have := R four x hx c
  have e : shares x c = 1 / n := by
    have ne : normSq (comesTo (x c)) ≠ 0 := fun e => by obtain ⟨i, hi⟩ := hx; exact hi (normSq_eq_zero.1 ((alike i c).trans e))
    unfold shares; rw [Finset.sum_congr rfl fun i _ => alike i c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rwa [e] at this
end Together

/-! ## 4. A clock keeps what is said of one try -/
section Clock
variable {n : ℕ}

theorem both_to {a b : ℕ → ℝ} {v : ℝ} (ha : Tendsto a atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 v)) : AsOften a b := by simpa [AsOften] using ha.sub hb
theorem far_always (p : Prop) [Decidable p] : Tendsto (far fun _ => p) atTop (𝓝 (if p then 1 else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M M0
  have : (M : ℝ) ≠ 0 := by exact_mod_cast M0.ne'
  by_cases h : p <;> simp [far, h, this]

/-- what a list of moments comes to, but for the common factor -/
def inAll (l : List (Bool × Bool)) : G := ⟨(l.count (true, true) : ℤ) - l.count (false, false), (l.count (false, true) : ℤ) - l.count (true, false)⟩
/-- how much that is, squared, as a whole number -/
def heft (l : List (Bool × Bool)) : ℕ := (sq (inAll l)).toNat
theorem heft_is (l : List (Bool × Bool)) : normSq (comesTo l) = 2 * heft l := by
  have h : comesTo l = (1 + I) * num (inAll l) := by rw [by_counts]; simp only [num, inAll]
  have c : ((heft l : ℕ) : ℝ) = ((sq (inAll l) : ℤ) : ℝ) := by
    have e : ((heft l : ℕ) : ℤ) = sq (inAll l) := Int.toNat_of_nonneg (sq_nonneg' (inAll l))
    rw [← e, Int.cast_natCast]
  rw [h, map_mul, normSq_num, c]; norm_num [normSq_apply]
theorem shares_heft (x : Runs n) (c : Fin n) : shares x c = heft (x c) / ((∑ i, heft (x i) : ℕ) : ℝ) := by
  unfold shares; simp only [heft_is]; rw [← Finset.mul_sum, mul_div_mul_left _ _ two_ne_zero]; push_cast; rfl
theorem turns_pos {x : Runs n} (hx : NotAll x) : 0 < ∑ i, heft (x i) := by
  have : 0 < ∑ s, normSq (comesTo (x s)) := size_pos hx
  simp only [heft_is] at this; rw [← Finset.mul_sum] at this
  have : (0 : ℝ) < ∑ i, (heft (x i) : ℝ) := by linarith
  exact_mod_cast this
/-- the places laid out round a dial, each with as many marks as it comes to, squared -/
noncomputable def dial (x : Runs n) : Fin (∑ i, heft (x i)) ≃ Σ i, Fin (heft (x i)) := (Fintype.equivFinOfCardEq (by simp)).symm
/-- **a clock:** try after try, the hand goes on by one mark -/
noncomputable def clock : World := ⟨fun x hx j => (dial x ⟨j % ∑ i, heft (x i), Nat.mod_lt _ (turns_pos hx)⟩).1⟩
theorem clock_ends (x : Runs n) (hx : NotAll x) (c : Fin n) : Tendsto (part (clock.found x hx) c) atTop (𝓝 (shares x c)) := by
  have h := from_every_start (turns_pos hx) (fun j => clock.found x hx j = c) (fun r => if (dial x r).1 = c then 1 else 0) fun r => by
    have e : ∀ b : ℕ, clock.found x hx (r + (∑ i, heft (x i)) * b) = (dial x r).1 := fun b => by
      show (dial x ⟨_ % _, _⟩).1 = _
      congr 2; exact Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt r.2))
    simp only [e]; exact far_always _
  have count : (∑ r, if (dial x r).1 = c then (1 : ℝ) else 0) = heft (x c) := by
    rw [Equiv.sum_comp (dial x) fun s => if s.1 = c then (1 : ℝ) else 0, Fintype.sum_sigma, Finset.sum_eq_single c (fun i _ e => by simp [e]) (by simp)]; simp
  rw [count] at h; rw [shares_heft]; exact h

theorem shares_apart {a b : ℕ} (F : List (Doing a)) (lost : NothingLost F) (y : Runs (a * b)) (j : Fin b) : atSecond shares (allOf (F.map (toFirst b)) y) j = atSecond shares y j := by
  have at2 : ∀ (y : Runs (a * b)) (j : Fin b), atSecond shares y j = sizeAt y j / ∑ j, sizeAt y j := fun y j => by
    unfold atSecond shares; rw [← Finset.sum_div]; congr 1; exact in_all_sizes y
  obtain ⟨N, N0, hN⟩ := lost
  rw [at2, at2]; simp only [size_done hN, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by exact_mod_cast N0.ne')
theorem clock_second {a b : ℕ} (y : Runs (a * b)) (hy : NotAll y) (j : Fin b) : Tendsto (part (fun m => secondOf (clock.found y hy m)) j) atTop (𝓝 (atSecond shares y j)) :=
  (tendsto_finsetSum Finset.univ fun i _ => clock_ends y hy (two i j)).congr fun M => (second_far _ j M).symm

/-- **the clock keeps every reading of one try.** So they can all be kept, and by something that isn't chance at all -/
theorem a_clock_keeps_them : Readings clock where
  order x y hx hy p c := both_to (clock_ends x hx c) (by rw [show shares x c = shares y c from congrFun (the_squares_keep_them.order x y p) c]; exact clock_ends y hy c)
  round x i hx hy hi c := both_to (clock_ends _ hy c) (by rw [show shares (Function.update x i (x i ++ cycle)) c = shares x c from congrFun (the_squares_keep_them.round x i hi) c]; exact clock_ends x hx c)
  nothing x hx i hi j e := by
    have k : 0 < heft (x (dial x ⟨j % ∑ i, heft (x i), Nat.mod_lt _ (turns_pos hx)⟩).1) := Fin.pos (dial x ⟨j % ∑ i, heft (x i), Nat.mod_lt _ (turns_pos hx)⟩).2
    have e' : (dial x ⟨j % ∑ i, heft (x i), Nat.mod_lt _ (turns_pos hx)⟩).1 = i := e
    rw [e', hi] at k; exact absurd k (by simp [heft, inAll, sq])
  apart F lost y hy hz j := both_to (clock_second _ hz j) (by rw [shares_apart F lost y j]; exact clock_second y hy j)
  noted c x hx hy := both_to (clock_second _ hy 1) (by rw [the_squares_have_both.2 c x]; exact clock_ends x hx c)

/-- the same moment at the first two of four places -/
def twoAlike : Runs 4 := ![[(true, true)], [(true, true)], [], []]
theorem two_alike_left : NotAll twoAlike := ⟨0, by simp [twoAlike, comesTo, Simple.val]; intro h; simpa using congrArg Complex.re h⟩
theorem hefts : heft (twoAlike 0) = 1 ∧ heft (twoAlike 1) = 1 ∧ heft (twoAlike 2) = 0 ∧ heft (twoAlike 3) = 0 := by decide
/-- **but not what is said of two tries.** With the same moment at two places the clock never finds it twice running at the first, where the squares say one time in four -/
theorem but_not_two_tries : ¬ TriesTogether clock := fun T => by
  have h := every_k (how_often a_clock_keeps_them) T (n := 4) (k := 2) (by norm_num) twoAlike two_alike_left 0 fun _ => 0
  have sum : ∑ i, heft (twoAlike i) = 2 := by rw [Fin.sum_univ_four, hefts.1, hefts.2.1, hefts.2.2.1, hefts.2.2.2]
  have share : shares twoAlike 0 = 1 / 2 := by rw [shares_heft, sum, hefts.1]; norm_num
  have never : ∀ b, together 2 0 (clock.found twoAlike two_alike_left) b ≠ finFunctionFinEquiv fun _ => 0 := fun b e => by
    rw [word_at] at e
    have e0 : (dial twoAlike ⟨(0 + 2 * b + 0) % _, Nat.mod_lt _ (turns_pos two_alike_left)⟩).1 = 0 := e 0
    have e1 : (dial twoAlike ⟨(0 + 2 * b + 1) % _, Nat.mod_lt _ (turns_pos two_alike_left)⟩).1 = 0 := e 1
    have one : ∀ s t : Σ i, Fin (heft (twoAlike i)), s.1 = 0 → t.1 = 0 → s = t := by
      rintro ⟨i, s⟩ ⟨j, t⟩ (rfl : i = 0) (rfl : j = 0)
      have hs := s.2; have ht := t.2; have := hefts.1
      exact congrArg _ (Fin.ext (by omega))
    have := congrArg Fin.val ((dial twoAlike).injective (one _ _ e0 e1))
    simp only [sum] at this; omega
  have zero : Tendsto (part (together 2 0 (clock.found twoAlike two_alike_left)) (finFunctionFinEquiv fun _ => 0)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun M => by simp [part, far, never]
  have := tendsto_nhds_unique h zero
  rw [Fin.prod_univ_two, share] at this; norm_num at this
end Clock
end Minimal.Stages.Own.Two.Often
#print axioms Minimal.Stages.Own.Two.Often.how_often
#print axioms Minimal.Stages.Own.Two.Often.carries_over
#print axioms Minimal.Stages.Own.Two.Often.every_word
#print axioms Minimal.Stages.Own.Two.Often.any_answer
#print axioms Minimal.Stages.Own.Two.Often.the_past_tells_nothing
#print axioms Minimal.Stages.Own.Two.Often.a_raw_die
#print axioms Minimal.Stages.Own.Two.Often.a_clock_keeps_them
#print axioms Minimal.Stages.Own.Two.Often.but_not_two_tries
