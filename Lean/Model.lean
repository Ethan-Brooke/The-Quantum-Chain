/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Forced

/-!
**The model meets the four conditions, and none of the four can be left out.**

For each condition there is a system, a rival, that meets the other three and not that one. The one that is without the second has three moves on two rings, and reaches 8 readings of 16.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading)

variable {S : Type} [Fintype S] [DecidableEq S] {C : System S}

/-! ### What an unchanged comparison says of its entries -/

omit [DecidableEq S] in
theorem table_go {A : S → S → ℝ} (h : ∀ s x y, table A (C.reads (C.does s x)) (C.reads (C.does s y)) = table A (C.reads x) (C.reads y)) (w : List C.Step) (x y : C.X) :
    table A (C.reads (C.go w x)) (C.reads (C.go w y)) = table A (C.reads x) (C.reads y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons s w ih => exact (ih _ _).trans (h s x y)

theorem table_tells {A B : S → S → ℝ} (h : ∀ o o', table A o o' = table B o o') (p q : S) : A p q = B p q := by
  let D : S → S → ℝ := fun p q => A p q - B p q
  have z : ∀ o o', table D o o' = 0 := fun o o' => by
    have : table D o o' = table A o o' - table B o o' := by simp only [table, D, sub_mul, Finset.sum_sub_distrib]
    rw [this, h, sub_self]
  let on : S → Bool := fun _ => true
  let off : S → S → Bool := fun r i => decide (i ≠ r)
  have sgoff : ∀ r i, sg (off r i) = 1 - 2 * if i = r then 1 else 0 := fun r i => by by_cases e : i = r <;> simp [off, sg, e]; norm_num
  have sgon : ∀ i, sg (on i) = 1 := fun i => by simp [on, sg]
  have row : ∀ o' : S → Bool, ∑ q, D p q * sg (o' q) = 0 := fun o' => by
    have a := z on o'; have b := z (off p) o'
    simp only [table, sgon, sgoff, mul_one] at a b
    have : ∑ i, ∑ q, D i q * (1 - 2 * if i = p then 1 else 0) * sg (o' q) = ∑ i, ∑ q, D i q * sg (o' q) - 2 * ∑ q, D p q * sg (o' q) := by
      have : ∀ i, ∑ q, D i q * (1 - 2 * if i = p then 1 else 0) * sg (o' q) = ∑ q, D i q * sg (o' q) - 2 * if i = p then ∑ q, D i q * sg (o' q) else 0 := fun i => by
        by_cases e : i = p
        · simp only [e, if_true, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
        · simp [e]
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this, a] at b; linarith
  have a := row on; have b := row (off q)
  simp only [sgon, sgoff, mul_one] at a b
  have : ∑ i, D p i * (1 - 2 * if i = q then 1 else 0) = ∑ i, D p i - 2 * D p q := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  rw [this, a] at b
  have : D p q = 0 := by linarith
  exact sub_eq_zero.1 this

theorem entries (every : ∀ o, ∃ x, C.reads x = o) {A : S → S → ℝ} (h : ∀ s x y, table A (C.reads (C.does s x)) (C.reads (C.does s y)) = table A (C.reads x) (C.reads y))
    {w : List C.Step} (ρ : Equiv.Perm S) (t : S → Bool) (hw : ∀ x i, C.reads (C.go w x) i = xor (C.reads x (ρ i)) (t i)) (p q : S) : A (ρ p) (ρ q) = sg (!t p) * sg (!t q) * A p q := by
  have x : ∀ a b, sg (xor a b) = sg a * sg (!b) := by intro a b; cases a <;> cases b <;> simp [sg]
  have ss : ∀ b, sg b * sg b = 1 := fun b => by cases b <;> simp [sg]
  let B : S → S → ℝ := fun p q => sg (!t (ρ.symm p)) * sg (!t (ρ.symm q)) * A (ρ.symm p) (ρ.symm q)
  have : ∀ o o', table B o o' = table A o o' := fun o o' => by
    obtain ⟨a, rfl⟩ := every o; obtain ⟨b, rfl⟩ := every o'
    rw [← table_go h w a b, table, table, ← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [B, Equiv.symm_apply_apply, hw, x]; ring
  have := table_tells this (ρ p) (ρ q)
  simp only [B, Equiv.symm_apply_apply] at this; exact this.symm

/-- **One measure, from a few moves:** all rings turned, any one ring turned half round by itself, and any ring brought to any other's place -/
theorem one_measure_of {n : ℕ} {C : System (Fin n × Bool)} (every : ∀ o, ∃ x, C.reads x = o)
    (turnAll : ∃ w, ∀ x a, C.reads (C.go w x) (a, false) = !C.reads x (a, true) ∧ C.reads (C.go w x) (a, true) = C.reads x (a, false))
    (half : ∀ r, ∃ w, ∀ x a b, C.reads (C.go w x) (a, b) = xor (C.reads x (a, b)) (decide (a = r)))
    (bring : ∀ r r', ∃ (w : List C.Step) (τ : Equiv.Perm (Fin n)), τ r = r' ∧ ∀ x a b, C.reads (C.go w x) (a, b) = C.reads x (τ a, b)) : OneMeasure C := by
  intro A symm inv
  have apart : ∀ a b a' b', a ≠ a' → A (a, b) (a', b') = 0 := fun a b a' b' ne => by
    obtain ⟨w, hw⟩ := half a
    have := entries every inv (Equiv.refl _) (fun i => decide (i.1 = a)) (fun x i => hw x i.1 i.2) (a, b) (a', b')
    simp [sg, Ne.symm ne] at this; linarith
  obtain ⟨w, hw⟩ := turnAll
  let ν : Equiv.Perm Bool := ⟨Bool.not, Bool.not, by decide, by decide⟩
  have T := entries (w := w) every inv (Equiv.prodCongr (Equiv.refl (Fin n)) ν) (fun i => !i.2) (fun x i => by
    obtain ⟨a, b⟩ := i; cases b
    · simp [(hw x a).1, ν]
    · simp [(hw x a).2, ν])
  have dg : ∀ a, A (a, true) (a, true) = A (a, false) (a, false) := fun a => by have := T (a, false) (a, false); simpa [sg, ν] using this
  have off : ∀ a, A (a, false) (a, true) = 0 := fun a => by
    have := T (a, false) (a, true); have s := symm (a, false) (a, true)
    simp [sg, ν] at this; linarith
  have eq : ∀ a a', A (a, false) (a, false) = A (a', false) (a', false) := fun a a' => by
    obtain ⟨w, τ, h, hw⟩ := bring a a'
    have := entries every inv (Equiv.prodCongr τ (Equiv.refl Bool)) (fun _ => false) (fun x i => by obtain ⟨a, b⟩ := i; simpa using hw x a b) (a, false) (a, false)
    simp [sg, h] at this; exact this.symm
  by_cases n0 : Nonempty (Fin n)
  · obtain ⟨z⟩ := n0
    refine ⟨A (z, false) (z, false), ?_⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩
    by_cases e : a = a'
    · subst e
      cases b <;> cases b'
      · simpa using eq a z
      · simpa using off a
      · simpa using (symm _ _).trans (off a)
      · simpa using (dg a).trans (eq a z)
    · rw [apart _ _ _ _ e, if_neg (by simp [e])]
  · exact ⟨0, fun p => (n0 ⟨p.1⟩).elim⟩

/-! ### The model meets them -/

/-- how a reading of rings shows at the marks -/
def marks {n : ℕ} (x : Reading n) (p : Fin n × Bool) : Bool := if p.2 then (x p.1).2 else (x p.1).1

theorem marks_all {n : ℕ} (o : Fin n × Bool → Bool) : ∃ x, marks x = o := ⟨fun a => (o (a, false), o (a, true)), by funext ⟨a, b⟩; cases b <;> simp [marks]⟩

omit [DecidableEq S] in
theorem keeps_of (ρ : Equiv.Perm S) (t : S → Bool) {o o' u u' : S → Bool} (h : ∀ i, u i = xor (o (ρ i)) (t i)) (h' : ∀ i, u' i = xor (o' (ρ i)) (t i)) : same u u' = same o o' := by
  classical
  unfold same
  refine Finset.card_equiv ρ fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, h']
  cases o (ρ i) <;> cases o' (ρ i) <;> cases t i <;> simp

variable [Minimal.Stages.Movers]

/-- **the minimal model's page as a system** -/
def model (n : ℕ) : System (Fin n × Bool) where
  X := Reading n
  reads := marks
  Step := Simple.Step n (Minimal.Stages.Movers.many n)
  does := Simple.step (Minimal.Stages.Movers.mv n)

theorem model_go {n : ℕ} (u : Minimal.Stages.Run n) (x : Reading n) : (model n).go u x = Minimal.Stages.run u x := rfl

theorem model_nothing_lost (n : ℕ) : NothingLost (model n) := by
  intro s x y
  rcases s with r | j
  · refine keeps_of ⟨fun p => if p.1 = r then (p.1, !p.2) else p, fun p => if p.1 = r then (p.1, !p.2) else p, fun p => ?_, fun p => ?_⟩ (fun p => decide (p.1 = r) && !p.2) (fun i => ?_) (fun i => ?_)
    · by_cases e : p.1 = r <;> simp [e]
      ext <;> simp [e]
    · by_cases e : p.1 = r <;> simp [e]
      ext <;> simp [e]
    all_goals
      obtain ⟨a, b⟩ := i
      by_cases e : a = r <;> cases b <;> simp [model, marks, Simple.step, Simple.turn, e]
  · refine keeps_of (Equiv.prodCongr (Minimal.Stages.Movers.mv n j) (Equiv.refl Bool)) (fun _ => false) (fun i => ?_) (fun i => ?_) <;>
      (obtain ⟨a, b⟩ := i; cases b <;> simp [model, marks, Simple.step])

/-- **The model meets the four conditions,** at any number of rings -/
theorem the_model_meets_them (n : ℕ) : NothingLost (model n) ∧ AllReached (model n) ∧ OneMeasure (model n) ∧ ∃ w, HalfWay (model n) w := by
  have reach : ∀ x y : Reading n, ∃ u, marks (Minimal.Stages.run u x) = marks y := fun x y => by
    have goes : ∀ p q : Bool × Bool, ∃ m : Fin 4, Simple.turn^[m] p = q := by decide
    choose m hm using fun a => goes (x a) (y a)
    obtain ⟨u, hu⟩ := any_arrangement (Equiv.refl (Fin n)) fun a => (m a : ℕ)
    exact ⟨u, by rw [hu]; congr 1; funext a; exact hm a⟩
  have all_ : ∀ (x : Reading n) a, marks (Minimal.Stages.run (Minimal.Stages.knock n) x) (a, false) = !marks x (a, true) ∧ marks (Minimal.Stages.run (Minimal.Stages.knock n) x) (a, true) = marks x (a, false) := fun x a => by
    rw [knocked]; simp [marks, Simple.turn]
  have half : ∀ r, ∃ u, ∀ (x : Reading n) a b, marks (Minimal.Stages.run u x) (a, b) = xor (marks x (a, b)) (decide (a = r)) := fun r => by
    obtain ⟨u, hu⟩ := any_arrangement (Equiv.refl (Fin n)) fun a => if a = r then 2 else 0
    refine ⟨u, fun x a b => ?_⟩
    rw [hu]; by_cases e : a = r <;> cases b <;> simp [marks, Simple.turn, e]
  have bring : ∀ r r' : Fin n, ∃ u, ∀ (x : Reading n) a b, marks (Minimal.Stages.run u x) (a, b) = marks x (Equiv.swap r r' a, b) := fun r r' => by
    obtain ⟨u, hu⟩ := any_arrangement (Equiv.swap r r') fun _ => 0
    exact ⟨u, fun x a b => by rw [hu]; cases b <;> simp [marks]⟩
  have with_ : ∀ s (x : Reading n), marks (Minimal.Stages.run (Minimal.Stages.knock n) (Simple.step (Minimal.Stages.Movers.mv n) s x)) = marks (Simple.step (Minimal.Stages.Movers.mv n) s (Minimal.Stages.run (Minimal.Stages.knock n) x)) := fun s x => by
    rw [knocked, knocked]
    congr 1
    rcases s with r | j
    · funext a; by_cases e : a = r <;> simp [Simple.step, e]
    · rfl
  have twice : ∀ (x : Reading n) p, marks (Minimal.Stages.run (Minimal.Stages.knock n) (Minimal.Stages.run (Minimal.Stages.knock n) x)) p = !marks x p := fun x p => by
    rw [knocked, knocked]; obtain ⟨a, b⟩ := p; cases b <;> simp [marks, Simple.turn]
  refine ⟨model_nothing_lost n, ⟨⟨(fun _ => (true, true) : Reading n)⟩, fun x o => ?_⟩, one_measure_of marks_all ⟨Minimal.Stages.knock n, all_⟩ half (fun r r' => ?_), Minimal.Stages.knock n, with_, twice⟩
  · obtain ⟨y, rfl⟩ := marks_all o; exact reach x y
  · obtain ⟨u, hu⟩ := bring r r'; exact ⟨u, Equiv.swap r r', Equiv.swap_apply_left _ _, hu⟩

end Forcing
#print axioms Forcing.the_model_meets_them
