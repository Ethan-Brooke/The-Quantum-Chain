/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PassedThereAndBack

/-!
**A mirror passed there and back, or a round: for shares the two say the same.**
Take shares that go by which moments there are and not by their order, that sum to one, and that don't notice at a strip what is done without loss among the others. Three strips or more. Then these two say the same:
1. one balanced beam splitter that is passed there and back isn't noticed (`ThereAndBack`);
2. a round more at a strip that has a moment isn't noticed (`Rounds`).
That a strip without a moment is never found isn't used, nor that shares are not negative.
-/
set_option autoImplicit false
open Complex
namespace Minimal.Stages.Own.Two.Back
open Simple (turn val)
variable {n : ℕ} {s : Runs n → Fin n → ℝ}

def Rounds (s : Runs n → Fin n → ℝ) : Prop :=
  ∀ (y : Runs n) i, NotAll y → y i ≠ [] →
    s (Function.update y i (y i ++ cycle)) = s y

namespace Found
variable (h : Found s)
include h

/-- (I + iI) puts one opposite pair and its rotated copy into one round. -/
theorem a_pair_where_it_has_been (R : Rounds s) {x : Runs n} (hx : NotAll x)
    (a : Fin n) (ha : x a ≠ []) (t : Bool) : s (put x [(a,t)]) = s x := by
  let F : List (Doing n) := [⟨1,fun _ => 0⟩, ⟨1,fun _ => 1⟩]
  have lost : NothingLost F := nothing_lost (N := 2) (by decide) (fun z => by
    funext i; simp [F,sums,Doing.back,I_pow_three,one_back]
    linear_combination (-z i) * I_mul_I)
  have leaves : ∀ c, LeftAlone F c := by
    intro c P hp; simp [F] at hp; rcases hp with rfl | rfl <;> rfl
  have ne : allOf F x a ≠ [] := by simp [F, allOf, ha]
  rw [← h.all_alone lost leaves (left_put hx [(a,t)]), ← h.all_alone lost leaves hx,
    ← R _ a (still_there lost hx) ne]
  apply h.by_counts' (still_there lost (left_put hx _))
  intro i m
  by_cases e : i = a
  · subst i
    have C : cycle.count m = 1 := by revert m; decide
    have K : kind (away (turn m)) = !kind m := by revert m; decide
    rw [Function.update_self, List.count_append,C]
    simp only [count_allOf,F,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
       t0,t1,Equiv.Perm.coe_one,id,count_put,K]
    cases kind m <;> cases t <;> simp <;> omega
  · rw [Function.update_of_ne e]
    simp [F, allOf, put, Ne.symm e]

omit h in
theorem to_an_empty_strip {φ : List (Fin n × Bool) → Fin n → ℝ} (A : Lies φ)
    (N : 3 ≤ n) (t : Bool) (a : Fin n)
    (ha : ∀ L, φ ((a,t) :: L) = φ L)
    (again : ∀ c, φ [(c,t),(c,t)] = φ [(c,t)]) (b : Fin n) :
    φ [(b,t)] = φ [] := by
  by_cases e : b = a
  · subst b; exact ha []
  obtain ⟨c,ac,bc⟩ := one_more N a b
  have x : φ [(b,t)] b = φ [(c,t)] b := by
    have H := A.same_all_over N e ac.symm t [(c,t)]
    rw [again,ha] at H
    have E := A.third c a b t [(b,t)] bc e
    rw [ha, A.perm _ _ (List.Perm.swap (b,t) (c,t) [])] at E
    change φ [(b,t),(c,t)] b = φ [(b,t)] b at E
    rw [E] at H
    exact sub_eq_zero.mp (by simpa using H)
  rw [A.third c a b t [] bc e] at x
  have y := A.two_strips e t []
  rw [← ha []]
  funext r
  by_cases rb : r = b
  · subst r; exact x
  by_cases ra : r = a
  · subst r; linarith
  exact A.third b a r t [] rb ra

theorem a_pair_anywhere (N : 3 ≤ n) (R : Rounds s) {x : Runs n} (hx : NotAll x)
    (b : Fin n) (t : Bool) : s (put x [(b,t)]) = s x := by
  obtain ⟨a,ha⟩ := Classical.choice (show Nonempty {a // comesTo (x a) ≠ 0} from
    hx.elim fun i e => ⟨⟨i,e⟩⟩)
  have ne : x a ≠ [] := by intro e; apply ha; simp [e,comesTo]
  have add : ∀ (c : Fin n) (L : List (Fin n × Bool)), put x L c ≠ [] →
      s (put x ((c,t)::L)) = s (put x L) := by
    intro c L live
    rw [← h.a_pair_where_it_has_been R (left_put hx L) c live t]
    apply h.by_counts' (left_put hx _)
    intro i m
    rw [count_put,count_put,count_put,List.count_cons,List.count_cons,List.count_nil]
    ring
  have E := to_an_empty_strip (h.lies hx) N t a
    (fun L => add a L (by simp [put,ne]))
    (fun c => add c [(c,t)] (by cases t <;> simp [put,pr])) b
  simpa [show put x [] = x by funext i; simp [put]] using E

theorem pairs_anywhere (N : 3 ≤ n) (R : Rounds s) {x : Runs n} (hx : NotAll x)
    (L : List (Fin n × Bool)) : s (put x L) = s x := by
  induction L with
  | nil => simp [show put x [] = x by funext i; simp [put]]
  | cons p L ih =>
    rcases p with ⟨b,t⟩
    rw [← ih, ← h.a_pair_anywhere N R (left_put hx L) b t]
    refine h.by_counts' (left_put hx _) fun i m => ?_
    rw [count_put,count_put,count_put,List.count_cons,List.count_cons,List.count_nil]
    omega

theorem mirror_from_rounds (N : 3 ≤ n) (R : Rounds s) (d e : Fin n) :
    ThereAndBack s d e := by
  intro x hx
  have gg : ∀ i : Fin n, Equiv.swap d e (Equiv.swap d e i) = i := Equiv.swap_apply_self d e
  have H := h.passed_here hx []
  rw [show put x [] = x by funext i; simp [put], h.pairs_anywhere N R (left_twice hx)] at H
  rw [H, ← h.pairs_anywhere N R (left_twice hx) (besideOver (Equiv.swap d e) x)]
  symm
  refine h.by_counts' (left_put (left_twice hx) _) fun i m => ?_
  rw [count_back,count_put,count_besideOver _ gg,twice,List.count_append]
  ring

theorem mirror_or_round (N : 3 ≤ n) {d e : Fin n} (de : d ≠ e) :
    ThereAndBack s d e ↔ Rounds s :=
  ⟨fun tb _ i hx _ => h.a_round_leaves_nothing N de tb hx i,
    fun r => h.mirror_from_rounds N r d e⟩
end Found
end Minimal.Stages.Own.Two.Back
#print axioms Minimal.Stages.Own.Two.Back.Found.mirror_or_round
