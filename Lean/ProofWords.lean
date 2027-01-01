/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Statement
import MinimalStages
import MinimalSquare
import MainPaper

/-! The words of the formal statement and those of the published files say the same. -/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Paper50.Bridge

open Minimal (everyExchange)

variable {n m : ℕ}

/-- the published exchanges, one for each two strips -/
abbrev sw (n : ℕ) : Fin (n * n) → Equiv.Perm (Fin n) := everyExchange n

def toStep : Move n → Simple.Step n (n * n)
  | .step a => .inl a
  | .swap a b => .inr (finProdFinEquiv (a, b))

def ofStep : Simple.Step n (n * n) → Move n
  | .inl a => .step a
  | .inr j => .swap (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem to_of (s : Simple.Step n (n * n)) : toStep (ofStep s) = s := by
  rcases s with a | j
  · rfl
  · exact congrArg Sum.inr (finProdFinEquiv.apply_symm_apply j)
theorem of_to (s : Move n) : ofStep (toStep s) = s := by cases s <;> simp [toStep, ofStep]

abbrev up (u : Process n) : List (Simple.Step n (n * n)) := u.map toStep
abbrev ups (S : CoherentSum n) : List (List (Simple.Step n (n * n))) := S.map up
abbrev upss (E : Operation n) : List (List (List (Simple.Step n (n * n)))) := E.map ups
abbrev dn (u : List (Simple.Step n (n * n))) : Process n := u.map ofStep
abbrev dns (S : List (List (Simple.Step n (n * n)))) : CoherentSum n := S.map dn
abbrev dnss (E : List (List (List (Simple.Step n (n * n))))) : Operation n := E.map dns

theorem up_dn (u : List (Simple.Step n (n * n))) : up (dn u) = u := by
  simp only [up, dn, List.map_map]; rw [show toStep ∘ ofStep = (id : Simple.Step n (n * n) → _) from funext to_of, List.map_id]
theorem ups_dns (S : List (List (Simple.Step n (n * n)))) : ups (dns S) = S := by
  simp only [ups, dns, List.map_map]; rw [show up ∘ dn = (id : List (Simple.Step n (n * n)) → _) from funext up_dn, List.map_id]
theorem upss_dnss (E : List (List (List (Simple.Step n (n * n))))) : upss (dnss E) = E := by
  simp only [upss, dnss, List.map_map]; rw [show ups ∘ dns = (id : List (List (Simple.Step n (n * n))) → _) from funext ups_dns, List.map_id]
theorem dn_up (u : Process n) : dn (up u) = u := by
  simp only [up, dn, List.map_map]; rw [show ofStep ∘ toStep = (id : Move n → _) from funext of_to, List.map_id]
theorem dns_ups (S : CoherentSum n) : dns (ups S) = S := by
  simp only [ups, dns, List.map_map]; rw [show dn ∘ up = (id : Process n → _) from funext dn_up, List.map_id]

theorem next_is (s : State) : next s = Simple.turn s := rfl

theorem act_is (s : Move n) (x : Config n) : s.act x = Simple.step (sw n) (toStep s) x := by
  cases s with
  | step a =>
    funext b
    by_cases h : b = a
    · subst h; simp [Move.act, toStep, Simple.step, next_is]
    · simp [Move.act, toStep, Simple.step, h]
  | swap a b => funext c; simp [Move.act, toStep, Simple.step, everyExchange]

theorem run_is (u : Process n) (x : Config n) : run u x = Simple.steps (sw n) (up u) x := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih => show run u (s.act x) = Simple.steps (sw n) (up u) (Simple.step (sw n) (toStep s) x); rw [ih, act_is]

theorem agree_is (e x : Config n) : agree e x = ∑ a, (((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat) :=
  Finset.sum_congr rfl fun a _ => by
    generalize e a = s; generalize x a = t; obtain ⟨a, b⟩ := s; obtain ⟨c, d⟩ := t
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem overlap_is (e x : Config n) : overlap e x = Simple.score e x := by
  unfold overlap Simple.score; rw [agree_is]

theorem z_is (s : State) : z s = Simple.val s := rfl
theorem amplitude_is (P : Superposition n) : amplitude P = Simple.zs P := rfl
theorem norm_is (P : Superposition n) : norm P = Simple.self P := by
  unfold norm Simple.self; simp only [overlap_is]

theorem move_matrix (s : Move n) : s.matrix = Simple.M1 (sw n) (toStep s) := by
  cases s with
  | step a => rfl
  | swap a b => simp only [Move.matrix, toStep, Simple.M1, everyExchange, Equiv.symm_apply_apply]

theorem matrix_is (u : Process n) : matrix u = Simple.M (sw n) (up u) := by
  unfold matrix Simple.M; rw [List.map_map]; congr 2; exact List.map_congr_left fun s _ => move_matrix s

theorem sum_matrix (S : CoherentSum n) : S.matrix = Simple.Ms (sw n) (ups S) := by
  unfold CoherentSum.matrix Simple.Ms; rw [List.map_map]; congr 1; exact List.map_congr_left fun u _ => matrix_is u

theorem on_is (S : CoherentSum n) (P : Superposition n) : S.on P = Simple.done (sw n) (ups S) P := by
  unfold CoherentSum.on Simple.done
  rw [List.flatMap_map]
  exact congrArg (List.flatMap · S) (funext fun u => List.map_congr_left fun x _ => run_is u x)

theorem ensemble_norm (F : Ensemble n) : F.norm = (F.map Simple.self).sum := by
  unfold Ensemble.norm; congr 1; exact List.map_congr_left fun P _ => norm_is P

theorem on_norm (E : Operation n) (F : Ensemble n) :
    (E.on F).norm = ((upss E).map fun S => (F.map fun H => Simple.self (Simple.done (sw n) S H)).sum).sum := by
  rw [ensemble_norm]
  unfold Operation.on
  induction E with
  | nil => rfl
  | cons S E ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, show upss (S :: E) = ups S :: upss E from rfl, List.map_cons, List.sum_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun P _ => by rw [Function.comp_apply, on_is]

theorem weight_is (N : ℕ) (E : Operation n) (F : Ensemble n) : weight N E F = Simple.share (sw n) N (upss E) F := by
  unfold weight Simple.share; rw [on_norm, ensemble_norm]

instance movers : Minimal.Stages.Movers := Minimal.Stages.aMoverForEachTwo

theorem share_is (N : ℕ) (E : Operation n) (F : Ensemble n) : weight N E F = Minimal.Stages.share N (upss E) F := weight_is N E F

theorem density_is (F : Ensemble n) : density F = Minimal.Stages.density F := by
  unfold density Minimal.Stages.density Minimal.Stages.raw; rfl

theorem on_made (E : Operation n) (F : Ensemble n) : E.on F = Minimal.Stages.made (upss E) F := by
  unfold Operation.on Minimal.Stages.made
  rw [List.flatMap_map]
  exact congrArg (List.flatMap · E) (funext fun S => List.map_congr_left fun P _ => on_is S P)

theorem norm_amplitude (P : Superposition n) : (norm P : ℝ) = (∑ r, normSq (amplitude P r)) / 2 := by
  rw [norm_is, Minimal.self_sum]; rfl

theorem norm_zero (P : Superposition n) : norm P = 0 ↔ amplitude P = 0 := by
  have h := norm_amplitude P
  constructor
  · intro e; rw [e] at h
    have s : ∑ r, normSq (amplitude P r) = 0 := by push_cast at h; linarith
    funext r; exact normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 s r (Finset.mem_univ r))
  · intro e; rw [e] at h
    have : (norm P : ℝ) = 0 := by rw [h]; simp
    exact_mod_cast this

theorem norm_nonneg (P : Superposition n) : 0 ≤ norm P := by
  have h := norm_amplitude P
  have : (0 : ℝ) ≤ norm P := by rw [h]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) (by norm_num)
  exact_mod_cast this

theorem live_is (F : Ensemble n) : F.norm ≠ 0 ↔ Minimal.Stages.Live F := by
  unfold Ensemble.norm Minimal.Stages.Live
  constructor
  · intro h
    by_contra no
    push Not at no
    refine h (List.sum_eq_zero fun k hk => ?_)
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hk
    exact (norm_zero P).2 (no P hP)
  · rintro ⟨P, hP, ne⟩ h
    have le := List.single_le_sum (l := F.map Paper50.norm) (fun k hk => by
      obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hk; exact norm_nonneg Q) (norm P) (List.mem_map_of_mem hP)
    exact ne ((norm_zero P).1 (le_antisymm (h ▸ le) (norm_nonneg P)))

end Paper50.Bridge
