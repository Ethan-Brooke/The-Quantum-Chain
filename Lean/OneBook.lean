/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalStages

/-!
**The adding is one bill in one book.**

The score of a family after merged runs on a family is a sum over many trials. Set every one of those trials side by side, in a copy of the rings for each, and it is the score of one trial on one page: one reading to begin with, one run, one test, and one book.
-/

set_option autoImplicit false

namespace Minimal.Stages

open Simple (Bits turn Step)

variable [Movers] {n M : ℕ} {κ : Type} [DecidableEq κ]

/-- what the copy `c` reads -/
def copy (ring : κ × Fin n ≃ Fin M) (c : κ) (Z : Reading M) : Reading n := fun r => Z (ring (c, r))

/-- a run done in one copy, and nothing in the rest -/
theorem in_one_copy (ring : κ × Fin n ≃ Fin M) (c : κ) (u : Run n) : ∃ W : Run M, ∀ Z c', copy ring c' (run W Z) = if c' = c then run u (copy ring c' Z) else copy ring c' Z := by
  have one : ∀ s : Step n (Movers.many n), ∃ W : Run M, ∀ Z c', copy ring c' (run W Z) = if c' = c then run [s] (copy ring c' Z) else copy ring c' Z := fun s => by
    rcases s with r | j
    · refine ⟨[.inl (ring (c, r))], fun Z c' => funext fun a => ?_⟩
      have l : ∀ {k : ℕ} (q : Fin k) (z : Reading k) (b : Fin k), run [.inl q] z b = if b = q then turn (z b) else z b := fun q z b => rfl
      show run [.inl (ring (c, r))] Z (ring (c', a)) = _
      rw [l]
      by_cases h : c' = c
      · subst h
        rw [if_pos rfl, l]
        by_cases q : a = r
        · subst q; rw [if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg q, if_neg fun e => q (Prod.mk.inj (ring.injective e)).2]; rfl
      · rw [if_neg h, if_neg fun e => h (Prod.mk.inj (ring.injective e)).1]; rfl
    · obtain ⟨W, hW⟩ := every_move_is_a_run (ring.symm.trans ((Equiv.prodCongrRight fun c' => if c' = c then Movers.mv n j else 1).trans ring))
      refine ⟨W, fun Z c' => funext fun a => ?_⟩
      show run W Z (ring (c', a)) = _
      rw [hW]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongrRight_apply]
      by_cases h : c' = c
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
  induction u with
  | nil => exact ⟨[], fun Z c' => by split_ifs <;> rfl⟩
  | cons s u ih =>
    obtain ⟨W, hW⟩ := one s; obtain ⟨V, hV⟩ := ih
    refine ⟨W ++ V, fun Z c' => ?_⟩
    rw [run_append, hV, hW, show s :: u = [s] ++ u from rfl, run_append]
    split_ifs <;> rfl

/-- a run for each copy, all in one run -/
theorem in_every_copy [Fintype κ] (ring : κ × Fin n ≃ Fin M) (u : κ → Run n) : ∃ W : Run M, ∀ Z c, copy ring c (run W Z) = run (u c) (copy ring c Z) := by
  have some' : ∀ l : List κ, l.Nodup → ∃ W : Run M, ∀ Z c, copy ring c (run W Z) = if c ∈ l then run (u c) (copy ring c Z) else copy ring c Z := fun l => by
    induction l with
    | nil => exact fun _ => ⟨[], fun Z c => by rw [if_neg List.not_mem_nil]; rfl⟩
    | cons a l ih =>
      intro nd
      obtain ⟨W, hW⟩ := ih (List.nodup_cons.1 nd).2; obtain ⟨V, hV⟩ := in_one_copy ring a (u a)
      refine ⟨W ++ V, fun Z c => ?_⟩
      rw [run_append, hV, hW]
      by_cases h : c = a
      · subst h; rw [if_pos rfl, if_neg (List.nodup_cons.1 nd).1, if_pos (List.mem_cons_self)]
      · rw [if_neg h]; simp [h]
  obtain ⟨W, hW⟩ := some' Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨W, fun Z c => by rw [hW, if_pos (Finset.mem_toList.2 (Finset.mem_univ c))]⟩

theorem alike_in_copies [Fintype κ] (ring : κ × Fin n ≃ Fin M) (Y X : Reading M) : alike Y X = ∑ c, alike (copy ring c Y) (copy ring c X) := by
  rw [alike, ← Equiv.sum_comp ring, Fintype.sum_prod_type]; rfl

/-- **The theorem.** For a family `E`, merged runs `S` and a family `P` there is one page, with a copy of the rings for each trial. There is one run on it, that does in each copy that trial's run, whatever stands there. There is one reading to begin with,
that has in each copy the reading that the trial begins with, and one to test for. And there are lines that do the run and the test, from any page with a blank book that begins so. The bill, all in one book, is the number of rings and the score of `E` after `S` on `P` -/
theorem one_bill (E : Fam n) (S : Merged n) (P : Fam n) : ∃ (M : ℕ) (ring : (Fin E.length × Fin S.length × Fin P.length) × Fin n ≃ Fin M) (W : Run M) (X Y : Reading M) (w : List (Line M (Movers.many (M + 1)))),
    M = E.length * (S.length * P.length) * n ∧ (∀ c, copy ring c X = P[c.2.2] ∧ copy ring c Y = E[c.1]) ∧ (∀ Z c, copy ring c (run W Z) = run S[c.2.1] (copy ring c Z)) ∧ score Y W X = scores E S P ∧
    ∀ page : Page M, page.book = ∅ → page.reads = X → ((Minimal.run (Movers.mv (M + 1)) w page).book.card : ℤ) = M + scores E S P := by
  let ring : (Fin E.length × Fin S.length × Fin P.length) × Fin n ≃ Fin (E.length * (S.length * P.length) * n) := Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  obtain ⟨W, hW⟩ := in_every_copy ring fun c => S[c.2.1]
  let X : Reading (E.length * (S.length * P.length) * n) := fun a => (fun q : (Fin E.length × Fin S.length × Fin P.length) × Fin n => P[q.1.2.2] q.2) (ring.symm a)
  let Y : Reading (E.length * (S.length * P.length) * n) := fun a => (fun q : (Fin E.length × Fin S.length × Fin P.length) × Fin n => E[q.1.1] q.2) (ring.symm a)
  have hX : ∀ c, copy ring c X = P[c.2.2] := fun c => funext fun r => congrArg (fun q : (Fin E.length × Fin S.length × Fin P.length) × Fin n => P[q.1.2.2] q.2) (ring.symm_apply_apply (c, r))
  have hY : ∀ c, copy ring c Y = E[c.1] := fun c => funext fun r => congrArg (fun q : (Fin E.length × Fin S.length × Fin P.length) × Fin n => E[q.1.1] q.2) (ring.symm_apply_apply (c, r))
  obtain ⟨w, hw⟩ := a_whole_trial Y W
  have sc : score Y W X = scores E S P := by
    have tot : ((E.length * (S.length * P.length) * n : ℕ) : ℤ) = ∑ _c : Fin E.length × Fin S.length × Fin P.length, (n : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ]; simp [Fintype.card_prod]
    rw [score, alike_in_copies ring, tot]; push_cast
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, scores, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hW, hX, hY]; rfl
  refine ⟨_, ring, W, X, Y, w, rfl, fun c => ⟨hX c, hY c⟩, hW, sc, fun page h r => ?_⟩
  rw [hw page h, r, ← sc, score]; ring

end Minimal.Stages
#print axioms Minimal.Stages.one_bill
