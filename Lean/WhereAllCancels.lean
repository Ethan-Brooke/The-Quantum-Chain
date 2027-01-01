/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneNumberLeft
import WhatIsDoneElsewhere

/- All three controls concern formal lists and response laws. -/
namespace Minimal.Stages.Own.Rates
open Complex
open scoped Classical
variable {n : ℕ}

def Dark (x : Runs n) : Prop := ∀ t, comesTo (x t) = 0

theorem dark_step (x : Runs n) : Dark (fun a => (x a).map Simple.turn) ↔ Dark x := by
  simp [Dark, comesTo_turned]

theorem dark_mirror {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (x : Runs n) :
    Dark (mirrors a b c d x) ↔ Dark x := by
  constructor
  · intro h
    have ma := h a; have mb := h b; have mc := h c; have md := h d
    simp only [mirrors, if_true, if_neg ab.symm, if_neg ac.symm, if_neg ad.symm, if_neg bc.symm,
      if_neg bd.symm, if_neg cd.symm, comesTo_two, comesTo_away] at ma mb mc md
    intro i
    by_cases ia : i = a
    · rw [ia]; apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0); linear_combination ma + mb
    by_cases ib : i = b
    · rw [ib]; apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0); linear_combination ma - mb
    by_cases ic : i = c
    · rw [ic]; apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0); linear_combination mc + md
    by_cases id : i = d
    · rw [id]; apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0); linear_combination mc - md
    simpa [mirrors,ia,ib,ic,id] using h i
  · intro h i
    unfold mirrors
    split_ifs <;> simp [comesTo_two,comesTo_away,h _]

-- At total zero use the length shares, elsewhere the square shares.
noncomputable def hybrid (x : Runs n) : Fin n → ℝ :=
  if Dark x then by_ (mix 0) x else shares x

theorem hybrid_kept : Kept (hybrid (n := n)) := by
  have h0 : Kept (by_ (n := n) (mix 0)) := any_mix_keeps_them le_rfl zero_le_one
  have h1 : Kept (shares (n := n)) := the_squares_keep_it.kept
  have empty : ∀ x : Runs n, ∀ s, x s = [] → hybrid x s = 0 := by
    intro x s e
    unfold hybrid; split
    · exact h0.nothing x s e
    · exact h1.nothing x s e
  refine ⟨?_, ?_, empty, ?_, ?_, ?_, ?_⟩
  · intro x s; unfold hybrid; split
    · exact h0.share x s
    · exact h1.share x s
  · intro x s m e; unfold hybrid; split
    · exact h0.found x s m e
    · exact h1.found x s m e
  · intro x y e
    have u : Dark x ↔ Dark y := by
      unfold Dark
      have t : ∀ i, comesTo (x i) = comesTo (y i) := fun i => ((e i).map Simple.val).sum_eq
      simp only [t]
    simp only [hybrid,u,h0.order x y e,h1.order x y e]
  · intro x s o so
    have os : only o x s = [] := by simp [only,so]
    rw [empty _ _ os, sub_zero, mul_one]
    by_cases dark : Dark x
    · have remain : Dark (without s x) := by
        intro t
        by_cases e : t = s
        · simp [without,e,comesTo]
        · rw [without,Function.update_of_ne e]; exact dark t
      have h := h0.either x s o so
      rw [h0.nothing _ _ os,sub_zero,mul_one] at h
      simpa only [hybrid,if_pos dark,if_pos remain] using h
    · have h := h1.either x s o so
      rw [h1.nothing _ _ os,sub_zero,mul_one] at h
      by_cases e : Dark (without s x)
      · have z : ∀ t, t ≠ s → comesTo (x t) = 0 := by
          intro t ht
          simpa only [without, Function.update_of_ne ht] using e t
        have a : comesTo (x s) ≠ 0 := by
          intro k; apply dark; intro t
          by_cases ht : t = s
          · rwa [ht]
          exact z t ht
        have u : shares x s = 1 := by
          unfold shares
          rw [Finset.sum_eq_single s (fun t _ ts => by rw [z t ts,map_zero]) (by simp),
            div_self (by simpa using a)]
        rw [u, sub_self, zero_mul] at h
        simp only [hybrid, if_neg dark,u,sub_self,zero_mul,h]
      · simpa only [hybrid,if_neg dark,if_neg e] using h
  · intro x
    simp only [hybrid,dark_step,h0.step x,h1.step x]
  · intro a b c d x ab ac ad bc bd cd only4
    simp only [hybrid,dark_mirror ab ac ad bc bd cd]
    split
    · exact h0.mirror a b c d x ab ac ad bc bd cd only4
    · exact h1.mirror a b c d x ab ac ad bc bd cd only4

-- All-dark shares of a quarter per occupied strip work on four.
noncomputable def boundary (x : Runs 4) (c : Fin 4) : ℝ :=
  if Dark x then (if x c = [] then 0 else 1/4) else shares x c

theorem boundary_rules : NoTrace boundary := by
  have e : NoTrace (shares (n := 4)) := the_squares_keep_them
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y p; funext c
    have t : ∀ i, comesTo (x i) = comesTo (y i) := fun i => ((p i).map Simple.val).sum_eq
    have b : x c = [] ↔ y c = [] := by rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, (p c).length_eq]
    have dd : Dark x ↔ Dark y := by simp only [Dark,t]
    simp only [boundary,dd,b,e.order x y p]
  · intro x s hs; funext c
    have t : ∀ i, comesTo (Function.update x s (x s ++ cycle) i) = comesTo (x i) := by
      intro i
      by_cases a : i = s
      · rw [a,Function.update_self,comesTo_two,comesTo_cycle,add_zero]
      · rw [Function.update_of_ne a]
    have b : Function.update x s (x s ++ cycle) c = [] ↔ x c = [] := by
      by_cases a : c = s
      · simp [a,hs]
      · rw [Function.update_of_ne a]
    have dd : Dark (Function.update x s (x s ++ cycle)) ↔ Dark x := by simp only [Dark,t]
    simp only [boundary,dd,b,e.round x s hs]
  · intro x s h
    simp [boundary,h,e.nothing x s h]
  · intro x s h
    have a : ¬ Dark x := fun d => h (d s)
    simpa only [boundary,if_neg a] using e.one x s h
  · intro F c lost hc x
    have eq := e.elsewhere F c lost hc x
    obtain ⟨N,p,hN⟩ := lost
    have d : Dark (allOf F x) ↔ Dark x := by
      constructor
      · intro h s
        have z := hN x s
        rw [comesTo_allOf] at z
        have e0 : sums (F.map Doing.back) (fun t => comesTo (allOf F x t)) s = 0 := by
          simp [sums,h _,Function.comp_def]
        have nz : (N:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt p)
        exact (mul_eq_zero.mp (z.symm.trans e0)).resolve_left nz
      · intro h s
        rw [comesTo_allOf]
        simp [sums,h _]
    have b : allOf F x c = [] ↔ x c = [] := by
      have ne : F ≠ [] := by
        intro k; subst F
        have a := hN (fun _ => [(true,true)]) c
        simp [allOf,comesTo,Simple.val,Complex.ext_iff] at a
        omega
      constructor
      · intro a; by_contra u
        obtain ⟨P,hP⟩ := List.exists_mem_of_ne_nil F ne
        exact allOf_there hP (s := c) (x := x) (by rwa [hc P hP]) a
      · intro h
        simp only [allOf,List.flatMap_eq_nil_iff,List.map_eq_nil_iff]
        intro P hP; rwa [hc P hP]
    simp only [boundary,d,b,eq]

-- One possible additional convention, isolated from the existing rules.
theorem dark_if_vacant {q : Runs n → Fin n → ℝ} (h : NoTrace q)
    (vac : ∀ (x : Runs n) (s : Fin n), x s = [] → q (Function.update x s cycle) s = q x s)
    (x : Runs n) (d : Dark x) (s : Fin n) : q x s = 0 := by
  by_cases hs : x s = []
  · exact h.nothing x s hs
  have E : q x = q (Function.update x s cycle) := by
    apply h.only_the_sums
    · intro i
      by_cases hi : i = s
      · rw [hi,Function.update_self,d s,comesTo_cycle]
      · rw [Function.update_of_ne hi]
    · intro i
      by_cases hi : i = s
      · simp [hi,hs,cycle]
      · rw [Function.update_of_ne hi]
  have z := vac (Function.update x s []) s (Function.update_self _ _ _)
  rw [Function.update_idem] at z
  rw [E,z]
  exact h.nothing _ _ (Function.update_self _ _ _)

#print axioms dark_if_vacant
#print axioms hybrid_kept
#print axioms boundary_rules
end Minimal.Stages.Own.Rates
