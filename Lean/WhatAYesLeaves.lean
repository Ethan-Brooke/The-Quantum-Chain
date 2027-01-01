/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import AnyOtherQuestion

/-!
# What a "yes" leaves: the state after an answer

Two questions, one after the other: first in which group of places the system is, and then any other. Taken together they are one question with a pair for an answer, and it is asked by looking where the system is (`AnyOtherQuestion`).

Two things are asked of the first record (`InTurn`). *It stays:* whatever is asked later, the first answer comes as often as when it is asked alone. *It settles only what it shows:* where the first answer was sure, it makes no difference that it was asked.

*Results.*
* What is left is then fixed (`what_a_yes_leaves`): from there on all goes as if the system had only had its moments at the places that the answer names. This is Lüders' rule. No rule for what is left is assumed.
* Asked again, the answer is the same (`asked_again`). After a "yes" at one place nothing else of the run counts (`from_one_place`).
* For every later question there is such a pair, and it can be asked (`such_a_pair_can_be_asked`).
* The second demand is needed (`a_look_that_keeps_more`): a look that also keeps which place of the group it was meets the first, and leaves something else.

*Reference.* G. Lüders, *Über die Zustandsänderung durch den Meßprozeß*, Ann. Phys. (Leipzig) 8 (1951) 322.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n m m' : ℕ} {Γ T O : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T] [DecidableEq O]

/-! ## 1. Two questions in turn -/

/-- what the strips come to -/
noncomputable def amp (x : Runs n) : Fin n → ℂ := fun a => comesTo (x a)
/-- not everything cancels -/
def NotAll (x : Runs n) : Prop := ∃ a, comesTo (x a) ≠ 0
/-- the run with the moments of one group only -/
def kept (grp : Fin n → Γ) (g : Γ) (x : Runs n) : Runs n := fun a => if grp a = g then x a else []
/-- and with those of all the others -/
def dropped (grp : Fin n → Γ) (g : Γ) (x : Runs n) : Runs n := fun a => if grp a = g then [] else x a
/-- the numbers of one group only -/
noncomputable def onlyAt (grp : Fin n → Γ) (g : Γ) (z : Fin n → ℂ) : Fin n → ℂ := fun a => if grp a = g then z a else 0
/-- how often it's found in the group `g`, if that is all that's asked -/
noncomputable def alone (q : Runs (n + m) → Fin (n + m) → ℝ) (grp : Fin n → Γ) (x : Runs n) (g : Γ) : ℝ := ∑ a with grp a = g, q (withSpare m x) (Fin.castAdd m a)

/-- **two questions in turn, taken as one.** `A` gives the pairs: first the group, and then the answer that `later` asks for -/
structure InTurn (q : Runs (n + m) → Fin (n + m) → ℝ) (q' : Runs (n + m') → Fin (n + m') → ℝ) (grp : Fin n → Γ) (A : Asking n m (Γ × T)) (later : Asking n m' T) : Prop where
  /-- the first record stays: what is asked later doesn't change how often it comes -/
  stays : ∀ x, NotAll x → ∀ g, ∑ t, A.share q x (g, t) = alone q grp x g
  /-- it settles only what it shows: where the first answer was sure, nothing has changed -/
  only_what_it_shows : ∀ x g, NotAll x → (∀ a, grp a ≠ g → x a = []) → ∀ t, A.share q x (g, t) = later.share q' x t

omit [Fintype Γ] in
theorem amp_kept (grp : Fin n → Γ) (g : Γ) (x : Runs n) : amp (kept grp g x) = onlyAt grp g (amp x) := by
  funext a; by_cases e : grp a = g <;> simp [amp, kept, onlyAt, e, comesTo]
omit [Fintype Γ] in
theorem amp_split (grp : Fin n → Γ) (g : Γ) (x : Runs n) : amp x = amp (kept grp g x) + amp (dropped grp g x) := by
  funext a; by_cases e : grp a = g <;> simp [amp, kept, dropped, e, comesTo]
theorem not_all {x : Runs n} (h : ¬ NotAll x) : amp x = 0 := by
  funext a; by_contra e; exact h ⟨a, e⟩
theorem size_pos {x : Runs n} (h : NotAll x) : 0 < ∑ a, normSq (amp x a) := by
  obtain ⟨a, ha⟩ := h; exact Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a, Finset.mem_univ _, normSq_pos.2 ha⟩

omit [Fintype Γ] in
/-- the group alone comes as often as its squares -/
theorem alone_is {q : Runs (n + m) → Fin (n + m) → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) (grp : Fin n → Γ) {x : Runs n} (x0 : NotAll x) (g : Γ) :
    alone q grp x g = (∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a) := by
  obtain ⟨a₀, ha⟩ := x0
  have h0 : comesTo (withSpare m x (Fin.castAdd m a₀)) ≠ 0 := by rw [comesTo_spare]; simpa [spread] using ha
  have total : ∑ s, normSq (comesTo (withSpare m x s)) = ∑ a, normSq (amp x a) := by
    rw [Fin.sum_univ_add]; simp [comesTo_spare, spread, amp]
  unfold alone; rw [Finset.sum_congr rfl fun a _ => h.the_squares four _ h0 _]; unfold shares
  rw [← Finset.sum_div, total, Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases e : grp a = g <;> simp [e, onlyAt, comesTo_spare, spread, amp]

/-- **what never brings an answer adds nothing to it** -/
theorem Asking.adds_nothing (A : Asking n m O) (y r : Fin n → ℂ) (o : O) (h : A.weight r o = 0) : A.weight (y + r) o = A.weight y o := by
  unfold Asking.weight at h ⊢
  refine Finset.sum_congr rfl fun s hs => ?_
  have := normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => normSq_nonneg _).1 h s hs)
  rw [spread_add, sums_add, this, add_zero]

/-- **what a "yes" leaves.** The first answer is `g` as often as when it is asked alone; and from there on all goes as if only the places of `g` had had their moments -/
theorem what_a_yes_leaves {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}
    (I : InTurn q q' grp A later) {x : Runs n} (x0 : NotAll x) (g : Γ) (t : T) : A.share q x (g, t) = alone q grp x g * later.share q' (kept grp g x) t := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have share : ∀ {y : Runs n}, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (N * ∑ a, normSq (amp y a)) := fun {y} hy o => by
    obtain ⟨a, ha⟩ := hy; rw [h.how_often four A y ha o, hN]; rfl
  -- the others never bring the answer `g`
  have others : A.weight (amp (dropped grp g x)) (g, t) = 0 := by
    by_cases d : NotAll (dropped grp g x)
    · have none : alone q grp (dropped grp g x) g = 0 := by
        rw [alone_is h four grp d]
        have : ∀ a, onlyAt grp g (amp (dropped grp g x)) a = 0 := fun a => by by_cases e : grp a = g <;> simp [onlyAt, amp, dropped, e, comesTo]
        simp [this]
      have pos := mul_pos N0' (size_pos d)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by rw [share d]; exact div_nonneg (A.weight_nonneg _ _) pos.le).1 ((I.stays _ d g).trans none) t (Finset.mem_univ t)
      rw [share d, div_eq_zero_iff] at this; exact this.resolve_right pos.ne'
    · rw [not_all d]; exact A.weight_zero _
  have only : A.weight (amp x) (g, t) = A.weight (amp (kept grp g x)) (g, t) := by
    rw [amp_split grp g x]; exact A.adds_nothing _ _ _ others
  have X := size_pos x0
  rw [share x0, only, alone_is h four grp x0, ← amp_kept]
  by_cases k : NotAll (kept grp g x)
  · have K := size_pos k
    rw [← I.only_what_it_shows _ g k (fun a e => if_neg e) t, share k]; field_simp
  · rw [not_all k, A.weight_zero]; simp

/-- asked again, the answer is the same -/
theorem asked_again {q : Runs (n + m) → Fin (n + m) → ℝ} {q' : Runs (n + m') → Fin (n + m') → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) {grp : Fin n → Γ} {A : Asking n m (Γ × Γ)} {later : Asking n m' Γ}
    (I : InTurn q q' grp A later) (again : ∀ y, NotAll y → ∀ g, later.share q' y g = alone q grp y g) {x : Runs n} (x0 : NotAll x) (g g' : Γ) : A.share q x (g, g') = if g' = g then alone q grp x g else 0 := by
  rw [what_a_yes_leaves h four I x0]
  by_cases k : NotAll (kept grp g x)
  · rw [again _ k, alone_is h four grp k]
    have : ∀ a, onlyAt grp g' (amp (kept grp g x)) a = if g' = g then amp (kept grp g x) a else 0 := fun a => by
      by_cases e : grp a = g' <;> by_cases f : g' = g
      · simp [onlyAt, e, f]
      · have : grp a ≠ g := fun k => f (e.symm.trans k)
        simp [onlyAt, f, amp, kept, this, comesTo]
      · have : grp a ≠ g := fun k => e (k.trans f.symm)
        simp [onlyAt, e, amp, kept, this, comesTo]
      · simp [onlyAt, e, f]
    split_ifs with f
    · simp only [this, if_pos f]; rw [div_self (size_pos k).ne', mul_one]
    · simp [this, f]
  · rw [alone_is h four grp x0, ← amp_kept, not_all k]; simp

theorem Asking.weight_times (A : Asking n m O) (c : ℂ) (z : Fin n → ℂ) (o : O) : A.weight (c • z) o = normSq c * A.weight z o := by
  simp only [Asking.weight, spread_smul, sums_smul, normSq_mul, Finset.mul_sum]
/-- **after a "yes" at one place nothing else of the run counts:** two runs that can both be found at `a` go on alike from there -/
theorem from_one_place {q' : Runs (n + m') → Fin (n + m') → ℝ} (h : NoTrace q') (four : 4 ≤ n + m') (later : Asking n m' T) {x y : Runs n} (a : Fin n) (hx : comesTo (x a) ≠ 0) (hy : comesTo (y a) ≠ 0) (t : T) :
    later.share q' (kept id a x) t = later.share q' (kept id a y) t := by
  have one : ∀ {w : Runs n}, comesTo (w a) ≠ 0 → later.share q' (kept id a w) t = later.weight (Pi.single a 1) t / ∑ t, later.weight (Pi.single a 1) t := fun {w} hw => by
    have e : (fun b => comesTo (kept id a w b)) = comesTo (w a) • (Pi.single a 1 : Fin n → ℂ) := by
      funext b; by_cases ba : b = a
      · subst ba; simp [kept]
      · simp [kept, ba, comesTo]
    rw [h.how_often four later _ (a₀ := a) (by simpa [kept] using hw), e]
    simp only [later.weight_times, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (normSq_pos.2 hw).ne'
  rw [one hx, one hy]

/-! ## 2. Such a pair can always be asked -/

theorem num_star (w : G) : num (star w) = star (num w) := by simp [num, Zsqrtd.re_star, Zsqrtd.im_star]
theorem num_steps (k : ℕ) : num ((⟨0, 1⟩ : G) ^ k) = I ^ k := by
  induction k with
  | zero => simp [num]
  | succ k ih => rw [pow_succ, num_mul, ih, pow_succ]; congr 1; simp [num]
/-- the whole numbers of what is done: how much strip `s` has from strip `a` -/
def table (F : List (Doing (n + m))) (s : Fin (n + m)) (a : Fin n) : G := (F.map fun P => if P.src s = Fin.castAdd m a then (⟨0, 1⟩ : G) ^ P.steps s else 0).sum
theorem table_does (F : List (Doing (n + m))) (z : Fin n → ℂ) (s : Fin (n + m)) : sums F (spread m z) s = ∑ a, num (table F s a) * z a := by
  have at_place : ∀ u, spread m z u = ∑ a, if u = Fin.castAdd m a then z a else 0 := fun u => by
    refine Fin.addCases (fun b => ?_) (fun b => ?_) u
    · simp [spread]
    · have : ∀ a : Fin n, Fin.natAdd n b ≠ Fin.castAdd m a := fun a e => by have := congrArg Fin.val e; simp at this; omega
      simp [spread, this]
  induction F with
  | nil => simp [sums, table, num_zero]
  | cons P F ih =>
    simp only [sums, table, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp only [num_add, add_mul, Finset.sum_add_distrib]; congr 1
    rw [at_place, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [num_steps, num_zero]
theorem table_loses_nothing {F : List (Doing (n + m))} {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (a b : Fin n) :
    ∑ s, star (table F s a) * table F s b = if a = b then (N : G) else 0 := by
  let one : Fin n → Runs (n + m) := fun a => withSpare m (Function.update (fun _ => []) a [(true, true)])
  have v0 : val (true, true) ≠ 0 := by simpa [val] using one_I
  have at_one : ∀ a, (fun s => comesTo (one a s)) = spread m (Pi.single a (val (true, true))) := fun a => by
    funext s; rw [comesTo_spare]; congr 1; funext b; by_cases e : b = a
    · subst e; simp [comesTo]
    · simp [e, comesTo]
  have goes : ∀ a s, comesTo (allOf F (one a) s) = num (table F s a) * val (true, true) := fun a s => by
    rw [comesTo_allOf, at_one, table_does]; simp [Pi.single_apply]
  have k : ∑ s, star (num (table F s a) * val (true, true)) * (num (table F s b) * val (true, true)) = ∑ s, star (comesTo (one a s)) * ((N : ℂ) * comesTo (one b s)) := by
    refine (Finset.sum_congr rfl fun s _ => ?_).trans ((there_and_back F (fun s => comesTo (one a s)) (fun s => comesTo (allOf F (one b) s))).trans (Finset.sum_congr rfl fun s _ => ?_))
    · rw [← goes a, ← goes b, comesTo_allOf F (one a)]
    · rw [← hN, comesTo_allOf (F.map Doing.back)]
  have r : ∑ s, star (comesTo (one a s)) * ((N : ℂ) * comesTo (one b s)) = star (val (true, true)) * val (true, true) * num (if a = b then (N : G) else 0) := by
    rw [Fin.sum_univ_add]
    have l : ∀ c d : Fin n, comesTo (one c (Fin.castAdd m d)) = if d = c then val (true, true) else 0 := fun c d => by
      have := congrFun (at_one c) (Fin.castAdd m d); simp only [spread, Fin.append_left, Pi.single_apply] at this; exact this
    have r : ∀ (c : Fin n) (d : Fin m), comesTo (one c (Fin.natAdd n d)) = 0 := fun c d => by
      have := congrFun (at_one c) (Fin.natAdd n d); simpa only [spread, Fin.append_right] using this
    simp only [l, r]; by_cases ab : a = b
    · subst ab; simp [apply_ite star, num_nat]; ring
    · simp [apply_ite star, ab, Ne.symm ab, num_zero]
  have w0 : star (val (true, true)) * val (true, true) ≠ 0 := mul_ne_zero (star_ne_zero.2 v0) v0
  refine num_inj (mul_left_cancel₀ w0 (Eq.trans ?_ (k.trans r)))
  rw [num_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
  rw [num_mul, num_star, star_mul]; ring

omit [Fintype T] in
/-- the squares of the pair, from any later question: first keep the group, and then ask -/
theorem the_pair [Inhabited Γ] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)) (C : ℝ), 0 < C ∧ ∀ z g t, A.weight z (g, t) = C * later.weight (onlyAt grp g z) t := by
  obtain ⟨N, N0, hN⟩ := later.lossless
  let e := (Fintype.equivFin (Γ × Fin (n + m'))).symm
  let W : Matrix (Fin (Fintype.card (Γ × Fin (n + m')))) (Fin n) G := of fun j a => if grp a = (e j).1 then table later.doings (e j).2 a else 0
  have hW : Wᴴ * W = (N : G) • (1 : Matrix (Fin n) (Fin n) G) := by
    ext1 a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, W, of_apply]
    rw [Equiv.sum_comp e fun p => star (if grp a = p.1 then table later.doings p.2 a else 0) * (if grp b = p.1 then table later.doings p.2 b else 0), Fintype.sum_prod_type]
    have k := table_loses_nothing hN a b
    have each : ∀ g, ∑ s, star (if grp a = g then table later.doings s a else 0) * (if grp b = g then table later.doings s b else 0) = if grp a = g then (if grp b = g then (if a = b then (N : G) else 0) else 0) else 0 := fun g => by
      by_cases x : grp a = g <;> by_cases y : grp b = g <;> simp only [x, y, if_true, if_false, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, k]
    simp only [each]; rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
    by_cases ab : a = b
    · subst ab; simp
    · simp [ab]
  obtain ⟨A, hA⟩ := every_measurement_can_be_asked N0 W hW fun j => ((e j).1, later.answer (e j).2)
  refine ⟨_, A, 4 * N ^ 3, by positivity, fun z g t => ?_⟩
  rw [hA, Finset.sum_filter]; congr 1; simp only [W, of_apply]
  rw [Equiv.sum_comp e fun p => if (p.1, later.answer p.2) = (g, t) then normSq (∑ a, num (if grp a = p.1 then table later.doings p.2 a else 0) * z a) else 0, Fintype.sum_prod_type, Asking.weight, Finset.sum_filter]
  rw [Finset.sum_eq_single g (fun g' _ h => by simp [h]) (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Prod.mk.injEq, true_and]; split_ifs
  · rw [table_does]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases x : grp a = g <;> simp [onlyAt, x, num_zero]
  · rfl

theorem sizes (grp : Fin n → Γ) (z : Fin n → ℂ) : ∑ g, ∑ a, normSq (onlyAt grp g z a) = ∑ a, normSq (z a) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  simp only [onlyAt, apply_ite normSq, map_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
omit [Fintype Γ] in
/-- all the answers together, for the numbers of one group -/
theorem in_all_at (later : Asking n m' T) : ∃ N : ℕ, 0 < N ∧ ∀ (grp : Fin n → Γ) (g : Γ) (x : Runs n), ∑ t, later.weight (onlyAt grp g (amp x)) t = N * ∑ a, normSq (onlyAt grp g (amp x) a) := by
  obtain ⟨N, N0, hN⟩ := later.in_all
  exact ⟨N, N0, fun grp g x => by rw [← amp_kept]; exact hN _⟩

/-- **for every later question there is such a pair,** and it comes down to where it's found -/
theorem such_a_pair_can_be_asked [Inhabited Γ] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ (q : Runs (n + (k + k)) → Fin (n + (k + k)) → ℝ) (q' : Runs (n + m') → Fin (n + m') → ℝ), NoTrace q → NoTrace q' → 4 ≤ n + (k + k) → 4 ≤ n + m' → InTurn q q' grp A later := by
  obtain ⟨k, A, C, C0, hA⟩ := the_pair grp later
  obtain ⟨N, N0, hN⟩ := in_all_at (Γ := Γ) later
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  refine ⟨k, A, fun q q' h h' four four' => ?_⟩
  have total : ∀ x : Runs n, ∑ o, A.weight (amp x) o = C * (N * ∑ a, normSq (amp x a)) := fun x => by
    rw [Fintype.sum_prod_type]; simp only [hA, ← Finset.mul_sum, hN, sizes]
  have share : ∀ {y : Runs n}, NotAll y → ∀ g t, A.share q y (g, t) = later.weight (onlyAt grp g (amp y)) t / (N * ∑ a, normSq (amp y a)) := fun {y} hy g t => by
    obtain ⟨a, ha⟩ := hy; rw [h.how_often four A y ha]
    show A.weight (amp y) (g, t) / ∑ o, A.weight (amp y) o = _
    rw [total, hA]; exact mul_div_mul_left _ _ C0.ne'
  refine ⟨fun x x0 g => ?_, fun x g x0 none t => ?_⟩
  · simp only [share x0]; rw [← Finset.sum_div, hN, alone_is h four grp x0]; exact mul_div_mul_left _ _ N0'.ne'
  · have same : kept grp g x = x := by funext a; by_cases e : grp a = g <;> simp [kept, e, none]
    have tot := hN grp g x; rw [← amp_kept, same] at tot
    rw [share x0, ← amp_kept, same]
    obtain ⟨a, ha⟩ := x0; rw [h'.how_often four' later x ha]
    show _ = later.weight (amp x) t / ∑ t, later.weight (amp x) t
    rw [tot]

/-! ## 3. The second demand is needed -/

omit [Fintype Γ] [Fintype T] in
/-- a look that says only the group, but also keeps which of its places it was -/
theorem with_a_trace_of_which [NeZero n] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)) (C : ℝ), 0 < C ∧ ∀ z g t, A.weight z (g, t) = C * ∑ a with grp a = g, later.weight (onlyAt id a z) t := by
  have : Inhabited (Fin n) := ⟨0⟩
  obtain ⟨k, A, C, C0, hA⟩ := the_pair (id : Fin n → Fin n) later
  refine ⟨k, ⟨A.doings, A.lossless, fun s => (grp (A.answer s).1, (A.answer s).2)⟩, C, C0, fun z g t => ?_⟩
  rw [Finset.mul_sum]; simp only [← hA]
  simp only [Asking.weight, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun a _ => show (if grp a = g then ∑ s, (if A.answer s = (a, t) then normSq (sums A.doings (spread (k + k) z) s) else 0) else 0) = ∑ s, if grp a = g then (if A.answer s = (a, t) then normSq (sums A.doings (spread (k + k) z) s) else 0) else 0 by split_ifs <;> simp]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
  rcases h : A.answer s with ⟨b, u⟩
  rw [Finset.sum_eq_single b (fun a _ ab => by simp [Ne.symm ab]) (by simp)]
  by_cases x : grp b = g <;> by_cases y : u = t <;> simp [x, y]

/-- a mirror between two places, with two more beside them -/
def mirrorOfTwo : Asking 2 2 Bool where
  doings := [⟨1, ![0, 2, 0, 0]⟩, ⟨Equiv.swap 0 1, ![0, 0, 1, 1]⟩]
  lossless := nothing_lost (N := 2) (by norm_num) fun z => by
    funext s; fin_cases s
    · simp [sums, Doing.back, one_back]; ring
    · simp [sums, Doing.back, one_back, I_six]; ring
    · simp [sums, Doing.back, one_back, I_pow_three, Equiv.swap_apply_def]; linear_combination (-z 2) * I_mul_I
    · simp [sums, Doing.back, one_back, I_pow_three, Equiv.swap_apply_def]; linear_combination (-z 3) * I_mul_I
  answer s := decide (s = 0)
theorem mirror_yes (z : Fin 2 → ℂ) : mirrorOfTwo.weight z true = normSq (z 0 + z 1) := by
  have h : ∀ s : Fin (2 + 2), mirrorOfTwo.answer s = true ↔ s = 0 := fun s => by simp [mirrorOfTwo]
  have e : sums mirrorOfTwo.doings (spread 2 z) 0 = z 0 + z 1 := by
    have a : spread 2 z 0 = z 0 := rfl
    have b : spread 2 z 1 = z 1 := rfl
    simp [mirrorOfTwo, sums, a, b]
  simp only [Asking.weight, h, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, if_true, e]
theorem mirror_in_all (x : Runs 2) : ∑ t, mirrorOfTwo.weight (amp x) t = 2 * ∑ a, normSq (amp x a) := by
  have e : ∀ s, sums mirrorOfTwo.doings (spread 2 (amp x)) s = (![amp x 0 + amp x 1, amp x 0 - amp x 1, 0, 0] : Fin 4 → ℂ) s := fun s => by
    have a : spread 2 (amp x) 0 = amp x 0 := rfl
    have b : spread 2 (amp x) 1 = amp x 1 := rfl
    have c : spread 2 (amp x) 2 = 0 := rfl
    have d : spread 2 (amp x) 3 = 0 := rfl
    fin_cases s
    · simp [mirrorOfTwo, sums, a, b]
    · simp [mirrorOfTwo, sums, a, b]; ring
    · simp [mirrorOfTwo, sums, c, Equiv.swap_apply_def]
    · simp [mirrorOfTwo, sums, d, Equiv.swap_apply_def]
  simp only [Asking.weight]; rw [Finset.sum_fiberwise]; simp only [e]
  rw [show (∑ s : Fin (2 + 2), normSq ((![amp x 0 + amp x 1, amp x 0 - amp x 1, 0, 0] : Fin 4 → ℂ) s)) = ∑ s : Fin 4, normSq ((![amp x 0 + amp x 1, amp x 0 - amp x 1, 0, 0] : Fin 4 → ℂ) s) from rfl]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, normSq_apply]; ring

/-- one moment at each of two places -/
def onceEach : Runs 2 := fun _ => [(true, true)]
/-- **a look that says nothing, and yet keeps which of two places it was,** meets the first demand: its record stays. But the mirror after it finds the first place half the time; and without the look, or after one that keeps no more than it shows, always -/
theorem a_look_that_keeps_more : ∃ (k : ℕ) (A : Asking 2 (k + k) (Unit × Bool)), ∀ (q : Runs (2 + (k + k)) → Fin (2 + (k + k)) → ℝ) (q' : Runs (2 + 2) → Fin (2 + 2) → ℝ), NoTrace q → NoTrace q' → 4 ≤ 2 + (k + k) →
    (∀ x, NotAll x → ∀ g, ∑ t, A.share q x (g, t) = alone q (fun _ => ()) x g) ∧ A.share q onceEach ((), true) = 1 / 2 ∧ mirrorOfTwo.share q' onceEach true = 1 := by
  obtain ⟨k, A, C, C0, hA⟩ := with_a_trace_of_which (fun _ : Fin 2 => ()) mirrorOfTwo
  refine ⟨k, A, fun q q' h h' four => ?_⟩
  have two : ∀ (x : Runs 2) (a : Fin 2), ∑ t, mirrorOfTwo.weight (onlyAt id a (amp x)) t = 2 * normSq (amp x a) := fun x a => by
    rw [← amp_kept, mirror_in_all, amp_kept]; fin_cases a <;> simp [onlyAt, Fin.sum_univ_two]
  have total : ∀ x : Runs 2, ∑ t, A.weight (amp x) ((), t) = 2 * C * ∑ a, normSq (amp x a) := fun x => by
    simp only [hA, Finset.filter_true]; rw [← Finset.mul_sum, Finset.sum_comm]; simp only [two]; rw [← Finset.mul_sum]; ring
  have total' : ∀ x : Runs 2, ∑ o, A.weight (amp x) o = 2 * C * ∑ a, normSq (amp x a) := fun x => by rw [Fintype.sum_prod_type]; simpa using total x
  have share : ∀ {y : Runs 2}, NotAll y → ∀ o, A.share q y o = A.weight (amp y) o / (2 * C * ∑ a, normSq (amp y a)) := fun {y} hy o => by
    obtain ⟨a, ha⟩ := hy; rw [h.how_often four A y ha o]; show A.weight (amp y) o / ∑ o, A.weight (amp y) o = _; rw [total']
  have v : ∀ a, amp onceEach a = 1 + I := fun a => by simp [amp, onceEach, comesTo, val]
  have v2 : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
  have there : NotAll onceEach := ⟨0, by have := v 0; rw [amp] at this; rw [this]; exact one_I⟩
  refine ⟨fun x x0 g => ?_, ?_, ?_⟩
  · simp only [share x0]; rw [← Finset.sum_div, total, alone_is h four _ x0]
    have : onlyAt (fun _ : Fin 2 => ()) g (amp x) = amp x := by funext a; simp [onlyAt]
    have p := size_pos x0
    rw [this, div_self p.ne']; exact div_self (by positivity)
  · rw [share there, hA]; simp [mirror_yes, onlyAt, v, v2, Fin.sum_univ_two]; field_simp; norm_num
  · obtain ⟨a, ha⟩ := there
    rw [h'.how_often (by norm_num) mirrorOfTwo onceEach ha]
    show mirrorOfTwo.weight (amp onceEach) true / ∑ t, mirrorOfTwo.weight (amp onceEach) t = 1
    rw [mirror_in_all, mirror_yes]; simp only [v, v2, Fin.sum_univ_two]; simp [normSq_apply]; norm_num

end Minimal.Stages.Own
