/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Systems
import MinimalFourteen
import WhyPairs

/-!
**What the four conditions of `Systems.lean` give.**

Conditions 1, 2 and 4 give rings: the marks fall in pairs, and on each pair the half way step is the turn of the minimal model. Then every step of the system is a run of the minimal model's page: rings turned and rings exchanged.
-/

set_option autoImplicit false

open Matrix Complex

namespace Forcing

open Minimal.Stages (Reading Run Merged Fam Event State vec mat1 mat knocks test test_does every_move_is_a_run run_append)

variable {S : Type} [Fintype S] [DecidableEq S] {C : System S}

/-- readings of a system whose marks are put in pairs, as readings of rings -/
def shown {n : ℕ} (e : S ≃ Fin n × Bool) (o : S → Bool) : Reading n := fun a => (o (e.symm (a, false)), o (e.symm (a, true)))

omit [Fintype S] [DecidableEq S] in
theorem shown_inj {n : ℕ} (e : S ≃ Fin n × Bool) {o o' : S → Bool} (h : shown e o = shown e o') : o = o' := by
  funext p
  have := congrFun h (e p).1
  simp only [shown, Prod.mk.injEq] at this
  rcases c : (e p).2 with _ | _
  · have q : e.symm ((e p).1, false) = p := by rw [← c]; simp
    rw [← q]; exact this.1
  · have q : e.symm ((e p).1, true) = p := by rw [← c]; simp
    rw [← q]; exact this.2

omit [Fintype S] [DecidableEq S] in
theorem shown_all {n : ℕ} (e : S ≃ Fin n × Bool) (y : Reading n) : ∃ o, shown e o = y :=
  ⟨fun p => if (e p).2 then (y (e p).1).2 else (y (e p).1).1, by funext a; simp [shown]⟩

/-- what half way over does to the marks: it takes them in twos, with one of each two turned over -/
theorem half_way_pairs (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) {w : List C.Step} (h4 : HalfWay C w) :
    ∃ (ρ : Equiv.Perm S) (t : S → Bool), (∀ x i, C.reads (C.go w x) i = xor (C.reads x (ρ i)) (t i)) ∧ (∀ i, ρ (ρ i) = i) ∧ ∀ i, t (ρ i) = !t i := by
  obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every w
  have two : ∀ (o : S → Bool) i, xor (xor (o (ρ (ρ i))) (t (ρ i))) (t i) = !o i := fun o i => by
    obtain ⟨x, rfl⟩ := every o
    rw [← h4.2 x i, h, h]
  have back : ∀ i, ρ (ρ i) = i := fun i => by
    by_contra ne
    have a := two (fun p => decide (p = i)) i; have b := two (fun _ => false) i
    simp only [ne, decide_false, decide_true] at a b
    revert a b; cases t (ρ i) <;> cases t i <;> simp
  refine ⟨ρ, t, h, back, fun i => ?_⟩
  have := two (fun _ => false) i
  revert this; cases t (ρ i) <;> cases t i <;> simp

/-- **Rings.** Nothing is lost, every reading is met, and turning all over can be done in two alike goes. Then the marks fall in pairs, and each go is the turn on every pair -/
theorem rings (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) {w : List C.Step} (h4 : HalfWay C w) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a) := by
  classical
  obtain ⟨ρ, t, h, back, over⟩ := half_way_pairs h1 every h4
  let U := {i // t i = true}
  let f : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have tt : ∀ i, t i = false → t (ρ i) = true := fun i c => by rw [over, c]; rfl
  let e : S ≃ Fin (Fintype.card U) × Bool :=
    { toFun := fun i => if c : t i = true then (f ⟨i, c⟩, false) else (f ⟨ρ i, tt i (by simpa using c)⟩, true)
      invFun := fun a => if a.2 then ρ (f.symm a.1).1 else (f.symm a.1).1
      left_inv := fun i => by
        by_cases c : t i = true
        · simp [c]
        · simp [c, back]
      right_inv := by
        rintro ⟨a, b⟩
        have q := (f.symm a).2
        cases b
        · simp [q]
        · have nq : ¬ t (ρ (f.symm a).1) = true := by rw [over, q]; simp
          simp [nq, back] }
  refine ⟨_, e, fun x => ?_⟩
  funext a
  have q := (f.symm a).2
  have e0 : e.symm (a, false) = (f.symm a).1 := rfl
  have e1 : e.symm (a, true) = ρ (f.symm a).1 := rfl
  simp only [shown, e0, e1, h, back, over, q, Simple.turn]
  simp

/-! ### The other way to say it -/

theorem sum_same (o o' : S → Bool) : ∑ p, sg (o p) * sg (o' p) = 2 * (same o o' : ℝ) - Fintype.card S := by
  have one : ∀ p, sg (o p) * sg (o' p) = 2 * (if o p = o' p then 1 else 0) - 1 := fun p => by cases o p <;> cases o' p <;> simp [sg] <;> norm_num
  simp only [one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, same]

/-- **With one measure, the two ways to say the fourth condition are one.** -/
theorem across_is_half_way (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) (w : List C.Step) (some : Nonempty S) : Across C w ↔ HalfWay C w := by
  classical
  constructor
  · rintro ⟨g, p, x, y, xy, ne⟩
    obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every w
    let J : S → S → ℝ := fun p q => if q = ρ p then sg (!t p) else 0
    have after : ∀ (x y : C.X), table J (C.reads x) (C.reads y) = 2 * (same (C.reads x) (C.reads (C.go w y)) : ℝ) - Fintype.card S := fun x y => by
      rw [← sum_same, table]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (ρ p) (fun q _ hq => by simp [J, hq]) (by simp), h]
      simp only [J, if_true]
      cases C.reads x p <;> cases C.reads y (ρ p) <;> cases t p <;> simp [sg]
    obtain ⟨c, hc⟩ := h3 (fun p q => J p q + J q p) (fun p q => add_comm _ _) fun s x y => by
      have split : ∀ o o' : S → Bool, table (fun p q => J p q + J q p) o o' = table J o o' + table J o' o := fun o o' => by
        simp only [table, add_mul, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have go : ∀ x y, same (C.reads (C.does s x)) (C.reads (C.go w (C.does s y))) = same (C.reads x) (C.reads (C.go w y)) := fun x y => by rw [g s y]; exact h1 s x _
      rw [split, split, after, after, after, after, go, go]
    have moved : ρ p ≠ p := fun e => ne (by rw [h, h, e, xy])
    have c0 : c = 0 := by have := hc p p; simp [J, moved.symm] at this; exact this.symm
    subst c0
    have z : ∀ p q, J p q + J q p = 0 := fun p q => by rw [hc]; simp
    have sg0 : ∀ b, sg b ≠ 0 := fun b => by cases b <;> simp [sg]
    have back : ∀ i, ρ (ρ i) = i := fun i => by
      by_contra ne
      have := z i (ρ i); simp [J, Ne.symm ne] at this; exact sg0 _ this
    have over : ∀ i, t (ρ i) = !t i := fun i => by
      have := z i (ρ i); simp only [J, back, if_true] at this
      revert this; cases t i <;> cases t (ρ i) <;> simp [sg] <;> norm_num
    refine ⟨g, fun x i => ?_⟩
    rw [h, h, back, over]; cases C.reads x i <;> cases t i <;> rfl
  · intro h4
    obtain ⟨ρ, t, h, back, over⟩ := half_way_pairs h1 every h4
    obtain ⟨i⟩ := some
    have ne : ρ i ≠ i := fun e => by have := over i; rw [e] at this; cases c : t i <;> simp [c] at this
    obtain ⟨x, hx⟩ := every fun _ => false; obtain ⟨y, hy⟩ := every fun p => decide (p = ρ i)
    exact ⟨h4.1, i, x, y, by rw [hx, hy]; simp [ne.symm], by rw [h, h, hx, hy]; cases t i <;> simp⟩

/-! ### Every step is a run of the model's page -/

variable [Minimal.Stages.Movers]

/-- any way of moving the rings, with any turns, is a run -/
theorem any_arrangement {n : ℕ} (b : Equiv.Perm (Fin n)) (m : Fin n → ℕ) : ∃ u : Run n, ∀ x : Reading n, Minimal.Stages.run u x = fun a => Simple.turn^[m a] (x (b a)) := by
  have four : ∀ (k : ℕ) (p : Bool × Bool), Simple.turn^[k] p = Simple.turn^[k % 4] p := fun k p => by
    have : ∀ p, Simple.turn^[4] p = p := by decide
    conv_lhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply, Function.iterate_mul]
    congr 1; exact Function.iterate_fixed (this p) _
  have has : ∀ k : ℕ, ∃ p : Bool × Bool, knocks p % 4 = k % 4 := fun k => by
    have : ∀ j : Fin 4, ∃ p : Bool × Bool, knocks p % 4 = j := by decide
    exact this ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩
  choose c hc using fun a => has (m a)
  obtain ⟨u, hu⟩ := every_move_is_a_run (n := n) b
  exact ⟨u ++ test c, fun x => by rw [run_append, hu, test_does]; funext a; rw [four, hc, ← four]⟩

/-- **Every step is a run of the minimal model.** Once the marks are put in pairs so that half way is the turn, any steps of the system turn rings and exchange rings, and do no more -/
theorem steps_are_runs (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) {w : List C.Step} (h4 : HalfWay C w) {n : ℕ} (e : S ≃ Fin n × Bool)
    (he : ∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) (v : List C.Step) :
    ∃ u : Run n, ∀ x, shown e (C.reads (C.go v x)) = Minimal.Stages.run u (shown e (C.reads x)) := by
  classical
  obtain ⟨ρ, t, hv⟩ := steps_rearrange h1 every v
  -- the marks of a ring, and the step on them
  have tw : ∀ (o : S → Bool) a, ∃ x, C.reads x = o ∧ (C.reads (C.go w x) (e.symm (a, false)) = !o (e.symm (a, true))) ∧ C.reads (C.go w x) (e.symm (a, true)) = o (e.symm (a, false)) := fun o a => by
    obtain ⟨x, rfl⟩ := every o
    have := congrFun (he x) a
    simp only [shown, Simple.turn, Prod.mk.injEq] at this
    exact ⟨x, rfl, this.1, this.2⟩
  have k0 : ∀ x a, C.reads (C.go w x) (e.symm (a, false)) = !C.reads x (e.symm (a, true)) := fun x a => by have := congrFun (he x) a; simp only [shown, Simple.turn, Prod.mk.injEq] at this; exact this.1
  have k1 : ∀ x a, C.reads (C.go w x) (e.symm (a, true)) = C.reads x (e.symm (a, false)) := fun x a => by have := congrFun (he x) a; simp only [shown, Simple.turn, Prod.mk.injEq] at this; exact this.2
  -- where a ring's first mark comes from settles where its second comes from
  have key : ∀ a, ∃ (b : Fin n) (m : ℕ), ∀ x, shown e (C.reads (C.go v x)) a = Simple.turn^[m] (shown e (C.reads x) b) := fun a => by
    rcases hb : e (ρ (e.symm (a, false))) with ⟨b, s⟩
    have from_ : ρ (e.symm (a, false)) = e.symm (b, s) := by rw [← hb]; simp
    -- second mark after v = first mark after (w then v ... ) read through w
    have second : ∀ x, C.reads (C.go v x) (e.symm (a, true)) = !C.reads (C.go v (C.go w x)) (e.symm (a, false)) := fun x => by
      rw [← go_with w h1 h4.1 v x, k0]; simp
    refine ⟨b, (if t (e.symm (a, false)) then 2 else 0) + if s then 3 else 0, fun x => ?_⟩
    have f1 : C.reads (C.go v x) (e.symm (a, false)) = xor (C.reads x (e.symm (b, s))) (t (e.symm (a, false))) := by rw [hv, from_]
    have f2 : C.reads (C.go v x) (e.symm (a, true)) = !xor (C.reads (C.go w x) (e.symm (b, s))) (t (e.symm (a, false))) := by rw [second, hv, from_]
    simp only [shown, f1, f2]
    cases s
    · rw [k0]
      generalize C.reads x (e.symm (b, false)) = p; generalize C.reads x (e.symm (b, true)) = q; generalize t (e.symm (a, false)) = r
      revert p q r; decide
    · rw [k1]
      generalize C.reads x (e.symm (b, false)) = p; generalize C.reads x (e.symm (b, true)) = q; generalize t (e.symm (a, false)) = r
      revert p q r; decide
  choose b m hm using key
  have sur : Function.Surjective b := by
    by_contra ns
    obtain ⟨r, hr⟩ : ∃ r, ∀ a, b a ≠ r := by simpa [Function.Surjective] using ns
    obtain ⟨o, ho⟩ := shown_all e fun _ => (true, true)
    obtain ⟨o', ho'⟩ := shown_all e fun a => if a = r then (false, false) else (true, true)
    obtain ⟨x, rfl⟩ := every o; obtain ⟨y, rfl⟩ := every o'
    have : shown e (C.reads (C.go v x)) = shown e (C.reads (C.go v y)) := by funext a; rw [hm, hm, ho, ho']; simp [hr a]
    have s := same_all.2 (shown_inj e this)
    rw [go_keeps h1] at s
    have := same_all.1 s
    rw [this, ho'] at ho
    have := congrFun ho r; simp at this
  obtain ⟨u, hu⟩ := any_arrangement (Equiv.ofBijective b ⟨Finite.injective_iff_surjective.2 sur, sur⟩) m
  exact ⟨u, fun x => by rw [hu]; funext a; rw [hm]; rfl⟩

end Forcing
#print axioms Forcing.across_is_half_way
#print axioms Forcing.steps_are_runs
