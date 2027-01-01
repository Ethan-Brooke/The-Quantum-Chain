/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsDoneToOne

/- That every question can be reduced to positions is used here for the question at which strip the system is found.
   No comparison of shares across different apparatuses is assumed. -/
set_option autoImplicit false
open Complex
namespace Minimal.Stages.Own.WhereAsked
variable {n m : ℕ} {q : Runs (n + m) → Fin (n + m) → ℝ}

def singleVisit (i : Fin n) : Runs n := fun j => if j = i then [(true,true)] else []

theorem live (i : Fin n) : NotAll (singleVisit i) := by
  exact ⟨i, by simpa [singleVisit,comesTo,Simple.val] using one_I⟩

/-- A single visit at i cannot be sent to another output. This zero
persists for every amplitude confined to i, including complete cancellation. -/
theorem one_column (A : Asking n m (Fin n)) (h : NoTrace q) (four : 4 ≤ n + m)
    (cal : ∀ i j : Fin n, i ≠ j → A.share q (singleVisit i) j = 0)
    (x : Runs n) {i j : Fin n} (ne : i ≠ j) :
    A.weight (onlyAt id i (amp x)) j = 0 := by
  obtain ⟨N,N0,_,hs⟩ := A.share_is h four
  rw [← amp_kept]
  by_cases hi : comesTo (x i) ≠ 0
  · have hv : comesTo (singleVisit i i) ≠ 0 := by
      simpa [singleVisit,comesTo,Simple.val] using one_I
    have t := from_one_place h four A i hi hv j
    have e : kept id i (singleVisit i) = singleVisit i := by
      funext u
      by_cases a : u = i <;> simp [kept,singleVisit,a]
    have k : NotAll (kept id i x) := ⟨i, by simpa [kept] using hi⟩
    rw [e,cal i j ne,hs _ k,div_eq_zero_iff] at t
    exact t.resolve_right (mul_pos (by exact_mod_cast N0) (size_pos k)).ne'
  · have e : amp (kept id i x) = 0 := by
      funext u
      by_cases a : u = i
      · subst u; simpa [amp,kept] using not_ne_iff.mp hi
      · simp [amp,kept,a,comesTo]
    rw [e]; exact A.weight_zero _

/-- A calibrated location question has the ordinary position shares,
including when the original system has only two or three strips. -/
theorem calibrated (A : Asking n m (Fin n)) (h : NoTrace q) (four : 4 ≤ n + m)
    (cal : ∀ i j : Fin n, i ≠ j → A.share q (singleVisit i) j = 0)
    {x : Runs n} (hx : NotAll x) (j : Fin n) :
    A.share q x j = normSq (amp x j) / ∑ k, normSq (amp x k) := by
  obtain ⟨N,N0,total,hs⟩ := A.share_is h four
  have p : (0:ℝ) < N := by exact_mod_cast N0
  have go : ∀ S : Finset (Fin n), j ∉ S →
      A.weight (onlyAt id j (amp x) + ∑ i ∈ S, onlyAt id i (amp x)) j =
      A.weight (onlyAt id j (amp x)) j := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert i S hi ih =>
      intro hj
      have ne : i ≠ j := fun e => hj (e ▸ Finset.mem_insert_self _ _)
      rw [Finset.sum_insert hi,add_comm (onlyAt id i (amp x)),← add_assoc,
          A.adds_nothing _ _ _ (one_column A h four cal x ne)]
      exact ih (fun e => hj (Finset.mem_insert_of_mem e))
  have E := go (Finset.univ.erase j) (Finset.notMem_erase _ _)
  rw [Finset.add_sum_erase _ (fun i => onlyAt id i (amp x)) (Finset.mem_univ j),
      ← parts_in_groups] at E
  have T := total (kept id j x)
  rw [amp_kept,Finset.sum_eq_single j (fun i _ hij => one_column A h four cal x hij.symm)
    (by simp)] at T
  rw [hs x hx,E,T,mul_div_mul_left _ _ p.ne']
  rw [Finset.sum_eq_single j (f := fun i => normSq (onlyAt id j (amp x) i))
    (by intro i _ hne; simp [onlyAt,hne]) (by simp)]
  simp [onlyAt]

/-- Only P for this particular question and the vacancy clause of T3. -/
theorem old_reading (w : Runs n → Fin n → ℝ)
    (empty : ∀ x i, x i = [] → w x i = 0)
    (A : Asking n m (Fin n)) (h : NoTrace q) (four : 4 ≤ n + m)
    (same : ∀ y, NotAll y → ∀ i, w y i = A.share q y i)
    {x : Runs n} (hx : NotAll x) (j : Fin n) :
    w x j = normSq (amp x j) / ∑ k, normSq (amp x k) := by
  rw [same x hx]
  apply calibrated A h four _ hx
  intro i k ne
  rw [← same _ (live i)]
  exact empty _ _ (if_neg ne.symm)

#print axioms live
#print axioms one_column
#print axioms calibrated
#print axioms old_reading
end Minimal.Stages.Own.WhereAsked
