/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperTwo
import ElsewhereFromTwo

/-!
**A question that another occupant puts comes down to where the occupant is found.**
Whatever asks is here itself an occupant, with places of its own. It stands at one of them, the same for every run. The two do together something that loses nothing, and then one looks where the asker is.
1. That is one of the questions that come down to where the occupant is found (`whatever_asks`).
2. How often the asker is found at each of its places goes by the squares (`the_asker_goes_by_the_squares`), so it can't tell two runs apart if one comes to a common multiple of the other at every strip (`no_asker_tells`).
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own.Ask
open Simple (turn val)
variable {n : ℕ}

section Asks
open Minimal.Stages.Own.Two
variable {m : ℕ}

/-- what is done, said of the same places under other names -/
def named (e : Fin m ≃ Fin n) (P : Doing n) : Doing m := ⟨(e.trans P.src).trans e.symm, fun s => P.steps (e s)⟩
theorem named_does (e : Fin m ≃ Fin n) (F : List (Doing n)) (y : Runs n) : allOf (F.map (named e)) (fun s => y (e s)) = fun s => allOf F y (e s) := by
  funext s; simp [allOf, named, List.flatMap_map]
theorem named_back (e : Fin m ≃ Fin n) (F : List (Doing n)) : (F.map (named e)).map Doing.back = (F.map Doing.back).map (named e) := by
  rw [List.map_map, List.map_map]; refine List.map_congr_left fun P _ => ?_
  simp only [Function.comp, named, Doing.back, Doing.mk.injEq]
  exact ⟨by ext; simp, by funext s; simp⟩
theorem named_loses_nothing (e : Fin m ≃ Fin n) {F : List (Doing n)} (h : NothingLost F) : NothingLost (F.map (named e)) := by
  obtain ⟨N, N0, hN⟩ := h
  refine ⟨N, N0, fun x s => ?_⟩
  have := hN (fun t => x (e.symm t)) (e s)
  have a : x = fun s => (fun t => x (e.symm t)) (e s) := by funext s; simp
  have d1 := named_does e F (fun t => x (e.symm t))
  have d2 := named_does e (F.map Doing.back) (allOf F fun t => x (e.symm t))
  rw [← a] at d1
  rw [named_back, d1, d2, this, Equiv.symm_apply_apply]

/-- the first's places beside the asker's place 0, and then all the others -/
def laidOut (n b : ℕ) : Fin (n + n * b) ≃ Fin (n * (b + 1)) :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm).trans <|
    (⟨Sum.elim (fun a => (a, 0)) fun p => (p.1, p.2.succ), fun q => if h : q.2 = 0 then .inl q.1 else .inr (q.1, q.2.pred h),
      fun q => by rcases q with a | ⟨a, k⟩ <;> simp, fun q => by
        obtain ⟨a, k⟩ := q
        by_cases h : k = 0
        · subst h; simp
        · simp [h]⟩ : Fin n ⊕ Fin n × Fin b ≃ Fin n × Fin (b + 1)).trans finProdFinEquiv

theorem laid_first {b : ℕ} (a : Fin n) : laidOut n b (Fin.castAdd _ a) = Two.two a 0 := by simp [laidOut, Two.two]
theorem laid_rest {b : ℕ} (k : Fin (n * b)) : laidOut n b (Fin.natAdd _ k) = Two.two (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2.succ := by simp [laidOut, Two.two]

theorem beside_laid {b : ℕ} (x : Runs n) : (fun s => Two.beside (b := b + 1) 0 x (laidOut n b s)) = withSpare (n * b) x := by
  funext s
  refine Fin.addCases (fun a => ?_) (fun k => ?_) s
  · rw [laid_first]; simp [Two.beside, withSpare]
  · rw [laid_rest]; simp [Two.beside, withSpare, Fin.succ_ne_zero]

/-- **3. Whatever asks is itself an occupant.** It has places of its own, and stands at its place 0, for every run. Let the two do together something that loses nothing. Do it, and then look where the one that asks is. That is one of the questions that come down to where the occupant is found: give it some places more where it has not been, do what loses nothing, and look where it is. `q` says how often the two together are found at each of their places -/
theorem whatever_asks {b : ℕ} (F : List (Doing (n * (b + 1)))) (lossless : NothingLost F) :
    ∃ A : Asking n (n * b) (Fin (b + 1)), ∀ (q : Runs (n * (b + 1)) → Fin (n * (b + 1)) → ℝ) (x : Runs n) (j : Fin (b + 1)),
      atSecond q (allOf F (Two.beside 0 x)) j = A.share (fun y s => q (fun t => y ((laidOut n b).symm t)) (laidOut n b s)) x j := by
  refine ⟨⟨F.map (named (laidOut n b)), named_loses_nothing _ lossless, fun s => Two.secondOf (a := n) (b := b + 1) (laidOut n b s)⟩, fun q x j => ?_⟩
  unfold Asking.share atSecond
  simp only
  rw [← beside_laid, named_does]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_filter, (laidOut n b).sum_comp fun s => if Two.secondOf (a := n) (b := b + 1) s = j then q (allOf F (Two.beside 0 x)) s else 0, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun k _ h => if_neg (by simpa [Two.secondOf] using h)) (by simp), if_pos (by simp [Two.secondOf])]
  rfl

/-- what loses nothing leaves something where there was something -/
theorem something_left {F : List (Doing n)} (h : NothingLost F) {x : Runs n} (x0 : NotAll x) : NotAll (allOf F x) := by
  obtain ⟨N, N0, hN⟩ := h
  obtain ⟨s, hs⟩ := x0
  by_contra none
  have zero : ∀ t, comesTo (allOf F x t) = 0 := fun t => by by_contra k; exact none ⟨t, k⟩
  have := hN x s
  rw [comesTo_allOf] at this
  have z : (fun t => comesTo (allOf F x t)) = fun _ => 0 := funext zero
  rw [z] at this
  have : (N : ℂ) * comesTo (x s) = 0 := by rw [← this]; unfold sums; exact List.sum_eq_zero fun v hv => by obtain ⟨P, _, rfl⟩ := List.mem_map.mp hv; simp
  exact hs ((mul_eq_zero.mp this).resolve_left (by exact_mod_cast N0.ne'))

/-- **4. The asker is found by the squares.** Let the two together be one raw occupant that keeps no trace, on four places or more. Then how often the one that asks is found at its place `j` is what the squares say of the two together -/
theorem the_asker_goes_by_the_squares {b : ℕ} {q : Runs (n * (b + 1)) → Fin (n * (b + 1)) → ℝ} (h : NoTrace q) (four : 4 ≤ n * (b + 1)) {F : List (Doing (n * (b + 1)))} (lossless : NothingLost F)
    {x : Runs n} (x0 : NotAll x) (j : Fin (b + 1)) : atSecond q (allOf F (Two.beside 0 x)) j = atSecond shares (allOf F (Two.beside 0 x)) j := by
  have : NotAll (Two.beside (b := b + 1) 0 x) := by
    obtain ⟨a, ha⟩ := x0; exact ⟨Two.two a 0, by simpa [Two.beside] using ha⟩
  obtain ⟨s, hs⟩ := something_left lossless this
  unfold atSecond; exact Finset.sum_congr rfl fun i _ => h.the_squares four _ hs _

/-- **5. What an asker can't tell.** If one run comes to a common multiple of what the other comes to, at every strip, then however an occupant asks, it's found at each of its places as often for the one as for the other -/
theorem no_asker_tells {b : ℕ} {F : List (Doing (n * (b + 1)))} {x y : Runs n} {c : ℂ} (c0 : c ≠ 0) (h : ∀ s, comesTo (x s) = c * comesTo (y s)) (j : Fin (b + 1)) :
    atSecond shares (allOf F (Two.beside 0 x)) j = atSecond shares (allOf F (Two.beside 0 y)) j := by
  have e : ∀ s, comesTo (allOf F (Two.beside 0 x) s) = c * comesTo (allOf F (Two.beside 0 y) s) := fun s => by
    rw [comesTo_allOf, comesTo_allOf, ← sums_smul]; congr 1; funext t
    simp only [Pi.smul_apply, smul_eq_mul, Two.beside]
    split_ifs
    · exact h _
    · simp [comesTo]
  unfold atSecond shares
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, map_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by simpa using c0)

end Asks
end Minimal.Stages.Own.Ask
#print axioms Minimal.Stages.Own.Ask.whatever_asks
#print axioms Minimal.Stages.Own.Ask.the_asker_goes_by_the_squares
#print axioms Minimal.Stages.Own.Ask.no_asker_tells
