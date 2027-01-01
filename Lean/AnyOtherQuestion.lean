/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import AKeeperOfTheSums
import AtOnce

/-!
# Any other question: do something first, and then look where it is

A question is asked in this way (`Asking`): give the system some places more where it has not been; do something that loses nothing; look at which place it is; and read the answer off the place.

* By the four conditions of `NoTrace` alone each answer then comes as often as a sum of squares (`NoTrace.how_often`).
* Sorkin's rule, that moments contribute singly and in pairs, is proved here and not assumed (`Asking.it_goes_in_pairs`). So whatever is asked in this way is a question in the sense of `Asked`, with all its conditions (`Asking.asked`).
* No such way of asking names `D` runs right for more than `n` of them (`Asking.no_such_way_does_better`).
* Every measurement of quantum theory with whole-number coefficients can be asked in this way, exactly (`every_measurement_can_be_asked`).

That every question can be asked in this way is not proved. For quantum measurements it has often been remarked: R. P. Feynman and A. R. Hibbs, *Quantum Mechanics and Path Integrals*, say that all of them could be made to reduce to measurements of position and time.

*Words.* An *occupant* is a system, and its *places*, also called *strips*, are its basis states. A *run* gives each place a list of *moments*, each of them one of the four states of the elementary unit. What a place *comes to* is the sum of its moments as complex numbers, which is its amplitude up to a common factor. A *round* is a full cycle of four steps. A run is *raw* if no record is made in it and nothing keeps a trace of it.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n m : ℕ} {O : Type}

/-! ## 1. Asking -/

/-- the run, and `m` places more where it has not been -/
def withSpare (m : ℕ) (x : Runs n) : Runs (n + m) := Fin.append x fun _ => []
/-- the numbers, and nothing at the spare places -/
def spread (m : ℕ) (z : Fin n → ℂ) : Fin (n + m) → ℂ := Fin.append z fun _ => 0
theorem comesTo_spare (x : Runs n) (s : Fin (n + m)) : comesTo (withSpare m x s) = spread m (fun a => comesTo (x a)) s := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) s
  · simp [withSpare, spread]
  · simp [withSpare, spread, comesTo]

/-- **a way of asking:** do something that loses nothing, then look where it is, and read the answer off the place -/
structure Asking (n m : ℕ) (O : Type) where
  doings : List (Doing (n + m))
  lossless : NothingLost doings
  answer : Fin (n + m) → O

variable [DecidableEq O]
/-- how often the answer is `o`, if `q` says how often it's found at each place -/
noncomputable def Asking.share (A : Asking n m O) (q : Runs (n + m) → Fin (n + m) → ℝ) (x : Runs n) (o : O) : ℝ := ∑ s with A.answer s = o, q (allOf A.doings (withSpare m x)) s
/-- the squares at the places that say `o` -/
noncomputable def Asking.weight (A : Asking n m O) (z : Fin n → ℂ) (o : O) : ℝ := ∑ s with A.answer s = o, normSq (sums A.doings (spread m z) s)

theorem sums_add (F : List (Doing n)) (y z : Fin n → ℂ) (s : Fin n) : sums F (y + z) s = sums F y s + sums F z s := by
  simp only [sums, Pi.add_apply, mul_add, List.sum_map_add]
theorem sums_smul (F : List (Doing n)) (c : ℂ) (z : Fin n → ℂ) (s : Fin n) : sums F (c • z) s = c * sums F z s := by
  simp only [sums, Pi.smul_apply, smul_eq_mul, ← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun _ _ => by ring
theorem spread_add (y z : Fin n → ℂ) : spread m (y + z) = spread m y + spread m z := by
  funext s; refine Fin.addCases (fun a => ?_) (fun b => ?_) s <;> simp [spread]
theorem spread_smul (c : ℂ) (z : Fin n → ℂ) : spread m (c • z) = c • spread m z := by
  funext s; refine Fin.addCases (fun a => ?_) (fun b => ?_) s <;> simp [spread]
omit [DecidableEq O] in
theorem comesTo_done (A : Asking n m O) (x : Runs n) (s : Fin (n + m)) : comesTo (allOf A.doings (withSpare m x) s) = sums A.doings (spread m fun a => comesTo (x a)) s := by
  rw [comesTo_allOf]; congr 1; exact funext (comesTo_spare x)

theorem Asking.weight_nonneg (A : Asking n m O) (z : Fin n → ℂ) (o : O) : 0 ≤ A.weight z o := Finset.sum_nonneg fun _ _ => normSq_nonneg _
theorem Asking.weight_zero (A : Asking n m O) (o : O) : A.weight 0 o = 0 := by
  have : ∀ s, sums A.doings (spread m (0 : Fin n → ℂ)) s = 0 := fun s => by
    have := sums_smul A.doings 0 (spread m (0 : Fin n → ℂ)) s; rwa [← spread_smul, zero_smul, zero_mul] at this
  simp [Asking.weight, this]
/-- to turn all alike makes no difference -/
theorem Asking.weight_turned (A : Asking n m O) (z : Fin n → ℂ) (o : O) : A.weight (I • z) o = A.weight z o := by
  simp only [Asking.weight, spread_smul, sums_smul, normSq_mul, normSq_I, one_mul]
/-- **jointness stops at pairs:** what three come to together is had from them singly and in twos -/
theorem Asking.it_goes_in_pairs (A : Asking n m O) (a b c : Fin n → ℂ) (o : O) :
    A.weight (a + b + c) o + A.weight a o + A.weight b o + A.weight c o = A.weight (a + b) o + A.weight (a + c) o + A.weight (b + c) o := by
  simp only [Asking.weight, spread_add, sums_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [normSq_apply, add_re, add_im]; ring

/-- in all, every answer together: the whole, so many times over -/
theorem Asking.in_all [Fintype O] (A : Asking n m O) : ∃ N : ℕ, 0 < N ∧ ∀ x : Runs n, ∑ o, A.weight (fun a => comesTo (x a)) o = N * ∑ a, normSq (comesTo (x a)) := by
  obtain ⟨N, N0, hN⟩ := A.lossless
  refine ⟨N, N0, fun x => ?_⟩
  have k := whole hN (withSpare m x)
  simp only [comesTo_done, comesTo_spare] at k
  rw [Fin.sum_univ_add (fun s => normSq (spread m (fun a => comesTo (x a)) s))] at k
  simp only [spread, Fin.append_left, Fin.append_right, map_zero, Finset.sum_const_zero, add_zero] at k
  simp only [Asking.weight]; rw [Finset.sum_fiberwise]; exact k

/-- **how often each answer comes,** by the four rules alone: the squares at the places that say so, out of all the squares -/
theorem NoTrace.how_often [Fintype O] {q : Runs (n + m) → Fin (n + m) → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) (A : Asking n m O) (x : Runs n) {a₀ : Fin n} (x0 : comesTo (x a₀) ≠ 0) (o : O) :
    A.share q x o = A.weight (fun a => comesTo (x a)) o / ∑ o, A.weight (fun a => comesTo (x a)) o := by
  obtain ⟨N, N0, hN⟩ := A.in_all
  have pos : 0 < ∑ o, A.weight (fun a => comesTo (x a)) o := by
    rw [hN]; refine mul_pos (by exact_mod_cast N0) (Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨a₀, Finset.mem_univ _, normSq_pos.2 x0⟩)
  have all : ∑ o, A.weight (fun a => comesTo (x a)) o = ∑ s, normSq (comesTo (allOf A.doings (withSpare m x) s)) := by
    simp only [Asking.weight, comesTo_done]; exact Finset.sum_fiberwise _ _ _
  obtain ⟨s₀, hs⟩ : ∃ s, comesTo (allOf A.doings (withSpare m x) s) ≠ 0 := by
    by_contra no; push Not at no; rw [all] at pos; simp [no] at pos
  unfold Asking.share
  rw [Finset.sum_congr rfl fun s _ => h.the_squares four _ hs s, all]
  unfold shares; rw [← Finset.sum_div]; simp only [Asking.weight, comesTo_done]

/-! ## 2. So it is a question in the article's sense -/

/-- the moments of each strip -/
def atStrips (F : List (Place n)) : Runs n := fun a => (F.filter fun m => m.1 = a).map Prod.snd
theorem comes_at (F : List (Place n)) : (fun a => comesTo (atStrips F a)) = comes F := by
  funext a
  induction F with
  | nil => simp [atStrips, comesTo, comes]
  | cons p F ih =>
    have c : comes (p :: F) a = (if p.1 = a then val p.2 else 0) + comes F a := by
      simp only [comes, List.map_cons, List.sum_cons, Pi.add_apply]; congr 1
      by_cases e : p.1 = a
      · subst e; simp
      · simp [e]
    rw [c, ← ih]; by_cases e : p.1 = a <;> simp [atStrips, comesTo, e]
theorem comes_turned (F : List (Place n)) : comes (allOn F) = I • comes F := by
  induction F with
  | nil => simp [allOn, comes]
  | cons p F ih =>
    simp only [allOn, comes, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, Simple.val_turn]; congr 1; funext a; by_cases e : a = p.1
    · subst e; simp
    · simp [Pi.single_eq_of_ne e]

/-- **whatever is asked in this way is a question in the article's sense,** pairs and all -/
noncomputable def Asking.asked [Fintype O] (A : Asking n m O) : Question n O where
  answer o :=
    { often := fun F => A.weight (comes F) o
      order := fun F K p => by rw [show comes F = comes K from (p.map _).sum_eq]
      pairs := fun a b c => by
        simp only [comes_two]; rw [show comes ([] : List (Place n)) = 0 from rfl, A.weight_zero, add_zero]; exact A.it_goes_in_pairs _ _ _ o
      cancel := fun F s x => by
        have : comes [(s, x), (s, turn (turn x))] = 0 := by
          funext a; have k : val (turn (turn x)) = -val x := by rw [Simple.val_turn, Simple.val_turn, ← mul_assoc, I_mul_I]; ring
          simp only [comes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, k, Pi.single_neg, Pi.neg_apply, Pi.zero_apply]; ring
        rw [comes_two, this, add_zero]
      relational := fun F => by rw [comes_turned, A.weight_turned]
      nothing := A.weight_zero o
      least := fun F => A.weight_nonneg _ o }
  stepped s F := by
    obtain ⟨N, _, hN⟩ := A.in_all
    have k := hN (atStrips (oneOn s F)); have k' := hN (atStrips F)
    simp only [congrFun (comes_at _)] at k k'
    show ∑ o, A.weight (comes (oneOn s F)) o = ∑ o, A.weight (comes F) o
    rw [k, k']; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [comes_oneOn]; split_ifs <;> simp [normSq_mul]
  exchanged s t F := by
    obtain ⟨N, _, hN⟩ := A.in_all
    have k := hN (atStrips (swapped s t F)); have k' := hN (atStrips F)
    simp only [congrFun (comes_at _)] at k k'
    show ∑ o, A.weight (comes (swapped s t F)) o = ∑ o, A.weight (comes F) o
    rw [k, k']; congr 1; simp only [comes_swapped]
    exact Equiv.sum_comp (Equiv.swap s t) fun a => normSq (comes F a)

/-- and by the four rules its answers come just as often as they are found -/
theorem NoTrace.found_as_asked [Fintype O] {q : Runs (n + m) → Fin (n + m) → ℝ} (h : NoTrace q) (four : 4 ≤ n + m) (A : Asking n m O) (F : List (Place n)) (F0 : comes F ≠ 0) (o : O) :
    A.share q (atStrips F) o = (A.asked.answer o).often F / ∑ o, (A.asked.answer o).often F := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 F0
  have := h.how_often four A (atStrips F) (a₀ := a) (by rw [congrFun (comes_at F) a]; exact ha) o
  rwa [comes_at] at this

/-- **no such way of asking does better than quantum theory:** of `D` runs, each to be named by some answers, the chances of naming it right come to no more than `n` in all -/
theorem Asking.no_such_way_does_better [Fintype O] (A : Asking n m O) {D : Type} [Fintype D] [DecidableEq D] (run : D → List (Place n)) (guess : O → D) :
    ∑ d, (∑ o with guess o = d, (A.asked.answer o).often (run d)) / (∑ o, (A.asked.answer o).often (run d)) ≤ n :=
  A.asked.no_way_of_asking_does_better run guess

/-! ## 3. Every measurement can be asked in this way -/

omit [DecidableEq O] in
theorem num_star_mul (w : G) : star w * w = ((sq w : ℤ) : G) := by
  ext
  · simp [sq, Zsqrtd.re_mul]
  · simp [Zsqrtd.im_mul]; ring

/-- **every measurement can be asked in this way.** It has a row of whole numbers `W j` for each of some results `j`, and all the rows together lose nothing. Then there is a way of asking,
with two more places for each result, whose answers come as often as quantum theory says: the squares of what the rows make of the run -/
theorem every_measurement_can_be_asked [Inhabited O] {k c : ℕ} (c0 : 0 < c) (W : Matrix (Fin k) (Fin n) G) (hW : Wᴴ * W = (c : G) • (1 : Matrix (Fin n) (Fin n) G)) (tells : Fin k → O) :
    ∃ A : Asking n (k + k) O, ∀ (z : Fin n → ℂ) (o : O), A.weight z o = 4 * c ^ 3 * ∑ j with tells j = o, normSq (∑ a, num (W j a) * z a) := by
  obtain ⟨α, β, hc⟩ := four_squares c
  let V : Matrix (Fin k ⊕ Fin k) (Fin n) G := of fun t a => Sum.elim (fun j => α * W j a) (fun j => β * W j a) t
  have hV : Vᴴ * V = ((c : G) * c) • (1 : Matrix (Fin n) (Fin n) G) := by
    have e : star α * α + star β * β = (c : G) := by rw [num_star_mul, num_star_mul]; exact_mod_cast congrArg (Int.cast : ℤ → G) hc
    ext1 a b
    have w := congrFun (congrFun hW a) b
    rw [Matrix.mul_apply] at w ⊢; rw [Fintype.sum_sum_type]
    have one : ∀ γ : G, ∑ j, star (γ * W j a) * (γ * W j b) = star γ * γ * ((c : G) • (1 : Matrix (Fin n) (Fin n) G)) a b := fun γ => by
      rw [← w, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_apply, star_mul]; ring
    refine (congrArg₂ (· + ·) (one α) (one β)).trans ?_
    rw [← add_mul, e, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  let C : G := c
  have sC : star C = C := by simp [C]
  let D : Matrix (Fin n ⊕ (Fin k ⊕ Fin k)) (Fin n ⊕ (Fin k ⊕ Fin k)) G := fromBlocks 0 (C • Vᴴ) (C • V) ((C * C) • 1 - V * Vᴴ)
  have hV' : Vᴴ * V = (C * C) • (1 : Matrix (Fin n) (Fin n) G) := hV
  have hD : Dᴴ * D = (C * C * (C * C)) • 1 := by
    have DD : Dᴴ = D := by
      simp only [D, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_smul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_one, star_mul, sC]
    have a1 : Vᴴ * (V * Vᴴ) = (C * C) • Vᴴ := by rw [← Matrix.mul_assoc, hV', Matrix.smul_mul, Matrix.one_mul]
    have a2 : V * Vᴴ * V = (C * C) • V := by rw [Matrix.mul_assoc, hV', Matrix.mul_smul, Matrix.mul_one]
    have a3 : V * Vᴴ * (V * Vᴴ) = (C * C) • (V * Vᴴ) := by rw [Matrix.mul_assoc, a1, Matrix.mul_smul]
    rw [DD, ← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply]
    congr 1
    · simp only [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, hV']; module
    · simp only [Matrix.zero_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a1, Matrix.mul_one]; module
    · simp only [Matrix.mul_zero, zero_add, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, a2, Matrix.one_mul]; module
    · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, a3, Matrix.one_mul, Matrix.mul_one]; module
  let E : Fin n ⊕ (Fin k ⊕ Fin k) ≃ Fin (n + (k + k)) := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let K : Fin (n + (k + k)) → Fin (n + (k + k)) → G := fun s t => D (E.symm s) (E.symm t)
  have hK : ∀ a b, ∑ s, star (K s a) * K s b = if a = b then ((c * c * (c * c) : ℕ) : G) else 0 := fun a b => by
    have := congrFun (congrFun hD (E.symm a)) (E.symm b)
    rw [Matrix.mul_apply] at this
    rw [Equiv.sum_comp E.symm fun t => star (D t (E.symm a)) * D t (E.symm b)]
    refine this.trans ?_
    rw [Matrix.smul_apply, Matrix.one_apply]; simp only [EmbeddingLike.apply_eq_iff_eq, smul_eq_mul, C]
    split_ifs <;> simp
  let answer : Fin n ⊕ (Fin k ⊕ Fin k) → O := Sum.elim (fun _ => default) (Sum.elim tells tells)
  refine ⟨⟨pattern K, pattern_loses_nothing (by positivity) hK, fun s => answer (E.symm s)⟩, fun z o => ?_⟩
  have gives : ∀ t, sums (pattern K) (spread (k + k) z) (E t) = 2 * ∑ a, num (D t (.inl a)) * z a := fun t => by
    rw [pattern_does]; congr 1
    rw [← Equiv.sum_comp E, Fintype.sum_sum_type]
    have l : ∀ a, spread (k + k) z (E (.inl a)) = z a := fun a => Fin.append_left _ _ a
    have r : ∀ b, spread (k + k) z (E (.inr b)) = 0 := fun b => Fin.append_right _ _ _
    simp [K, l, r]
  have cnum : num C = c := num_nat c
  have here : ∀ j a, D (.inr (.inl j)) (.inl a) = C * (α * W j a) := fun j a => by simp [D, V]
  have there : ∀ j a, D (.inr (.inr j)) (.inl a) = C * (β * W j a) := fun j a => by simp [D, V]
  have none : ∀ b a, D (.inl b) (.inl a) = 0 := fun b a => by simp [D]
  have out : ∀ (γ : G) j, normSq (2 * ∑ a, num (C * (γ * W j a)) * z a) = 4 * c ^ 2 * sq γ * normSq (∑ a, num (W j a) * z a) := fun γ j => by
    have : ∑ a, num (C * (γ * W j a)) * z a = c * (num γ * ∑ a, num (W j a) * z a) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [num_mul, num_mul, cnum]; ring
    rw [this, normSq_mul, normSq_mul, normSq_mul, normSq_num]; simp only [normSq_ofNat, normSq_natCast]; ring
  unfold Asking.weight
  rw [Finset.sum_filter, ← Equiv.sum_comp E, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, gives, here, there, none, out, answer, Sum.elim_inl, Sum.elim_inr, num_zero, zero_mul, Finset.sum_const_zero, mul_zero, map_zero, ite_self, zero_add]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]
  congr 1
  have : (sq α : ℝ) + sq β = c := by exact_mod_cast hc
  rw [← this]; ring

/-! ## 4. By hand: how far ahead is the second strip? -/

/-- the four rows: 1 and -i, `k` times over -/
def ahead : Matrix (Fin 4) (Fin 2) G := fun k a => if a = 0 then 1 else (⟨0, -1⟩ : G) ^ k.val
/-- **asked how many steps the second strip is ahead of the first,** when it's `t`: right 1 time in 2, one step off 1 in 4 on either side, and never two steps off -/
theorem how_far_ahead (t k : Fin 4) : (sq (∑ a, ahead k a * (![1, (⟨0, 1⟩ : G) ^ t.val] : Fin 2 → G) a) : ℚ) / (4 * 2) = (![1 / 2, 1 / 4, 0, 1 / 4] : Fin 4 → ℚ) (k - t) := by
  have : sq (∑ a, ahead k a * (![1, (⟨0, 1⟩ : G) ^ t.val] : Fin 2 → G) a) = (![4, 2, 0, 2] : Fin 4 → ℤ) (k - t) := by revert t k; decide
  rw [this]; generalize k - t = d; fin_cases d <;> norm_num
theorem ahead_loses_nothing : aheadᴴ * ahead = ((4 : ℕ) : G) • (1 : Matrix (Fin 2) (Fin 2) G) := by
  ext a b <;> revert a b <;> decide

end Minimal.Stages.Own
