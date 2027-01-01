/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
**Any system at all, and four plain conditions on it.**

The question: which conditions on a system lead to the model?

A system here has finitely many on-off marks that can be read, states, and steps. Nothing is said of rings, pairs, turns, numbers with two parts, squares, bills or chances. Each condition is a sentence that could be chosen as an input, or not.
What follows from them is in `Forced.lean`. No condition here is put forward as true of the world.
-/

set_option autoImplicit false

namespace Forcing

variable {S : Type} [Fintype S] [DecidableEq S]

/-- how many marks two readings have alike, and how many unlike -/
def same (o o' : S → Bool) : ℕ := (Finset.univ.filter fun p => o p = o' p).card
def unlike (o o' : S → Bool) : ℕ := (Finset.univ.filter fun p => ¬ o p = o' p).card

/-- **A system:** states, what each shows at the marks, and steps -/
structure System (S : Type) where
  X : Type
  reads : X → S → Bool
  Step : Type
  does : Step → X → X

variable (C : System S)

/-- steps one after another -/
def System.go (w : List C.Step) (x : C.X) : C.X := w.foldl (fun y s => C.does s y) x

/-- one for a mark that is on, and minus one for one that is off -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- a comparison of two readings that goes by pairs of marks -/
def table (A : S → S → ℝ) (o o' : S → Bool) : ℝ := ∑ p, ∑ q, A p q * sg (o p) * sg (o' q)

/-! ### The four conditions -/

/-- **1. Nothing is lost.** A step leaves any two states as much alike as they were. -/
def NothingLost : Prop := ∀ s x y, same (C.reads (C.does s x)) (C.reads (C.does s y)) = same (C.reads x) (C.reads y)

/-- **2. Everything can be reached.** There is a state, and from any state some steps lead to any reading. -/
def AllReached : Prop := Nonempty C.X ∧ ∀ x (o : S → Bool), ∃ w, C.reads (C.go w x) = o

/-- **3. One measure.** How much alike two readings are, up to scale, is the only comparison of them, the same both ways about, that no step changes. -/
def OneMeasure : Prop := ∀ A : S → S → ℝ, (∀ p q, A p q = A q p) →
  (∀ s x y, table A (C.reads (C.does s x)) (C.reads (C.does s y)) = table A (C.reads x) (C.reads y)) → ∃ c, ∀ p q, A p q = if p = q then c else 0

/-- some steps go with every step: before it or after it, the same is read -/
def GoesWithAll (w : List C.Step) : Prop := ∀ s x, C.reads (C.go w (C.does s x)) = C.reads (C.does s (C.go w x))

/-- **4. Half way over.** To turn every mark over can be done in two goes that are alike, by steps that go with every step. -/
def HalfWay (w : List C.Step) : Prop := GoesWithAll C w ∧ ∀ x p, C.reads (C.go w (C.go w x)) p = !C.reads x p

/-- another way to say the fourth: at some mark, what is read after isn't settled by what that mark read before -/
def Across (w : List C.Step) : Prop := GoesWithAll C w ∧ ∃ p x y, C.reads x p = C.reads y p ∧ C.reads (C.go w x) p ≠ C.reads (C.go w y) p

/-! ### What the first gives: steps only rearrange the marks, and turn some over -/

variable {C}

theorem same_add_unlike (o o' : S → Bool) : same o o' + unlike o o' = Fintype.card S := by
  rw [same, unlike, Finset.card_filter_add_card_filter_not]; rfl

theorem same_all {o o' : S → Bool} : same o o' = Fintype.card S ↔ o = o' := by
  constructor
  · intro h
    have := (Finset.card_eq_iff_eq_univ _).1 h
    funext p; have m := Finset.mem_univ p; rw [← this] at m; exact (Finset.mem_filter.1 m).2
  · rintro rfl; simp [same]

theorem unlike_flip (u v : S → Bool) (q : S) : (u q = v q → unlike u (Function.update v q (!v q)) = unlike u v + 1) ∧ (u q ≠ v q → unlike u (Function.update v q (!v q)) + 1 = unlike u v) := by
  classical
  let A := Finset.univ.filter fun p => p ≠ q ∧ ¬ u p = v p
  have qA : q ∉ A := by simp [A]
  constructor
  · intro h
    have h1 : (Finset.univ.filter fun p => ¬ u p = v p) = A := by ext p; by_cases e : p = q <;> simp [A, e, h]
    have h2 : (Finset.univ.filter fun p => ¬ u p = Function.update v q (!v q) p) = insert q A := by ext p; by_cases e : p = q <;> simp [A, e, h]
    rw [unlike, unlike, h1, h2, Finset.card_insert_of_notMem qA]
  · intro h
    have f : u q = !v q := by cases a : u q <;> cases b : v q <;> simp_all
    have h1 : (Finset.univ.filter fun p => ¬ u p = v p) = insert q A := by ext p; by_cases e : p = q <;> simp [A, e, h]
    have h2 : (Finset.univ.filter fun p => ¬ u p = Function.update v q (!v q) p) = A := by ext p; by_cases e : p = q <;> simp [A, e, f]
    rw [unlike, unlike, h1, h2, Finset.card_insert_of_notMem qA]

/-- **What keeps likeness only rearranges the marks, each turned over or not** -/
theorem rearranges (f : (S → Bool) → S → Bool) (h : ∀ o o', same (f o) (f o') = same o o') : ∃ (ρ : Equiv.Perm S) (t : S → Bool), ∀ o i, f o i = xor (o (ρ i)) (t i) := by
  classical
  have hu : ∀ o o', unlike (f o) (f o') = unlike o o' := fun o o' => by have a := same_add_unlike (f o) (f o'); have b := same_add_unlike o o'; rw [h] at a; omega
  let z : S → Bool := fun _ => false
  let e : S → S → Bool := fun q => Function.update z q (!z q)
  have one : ∀ q, unlike (f z) (f (e q)) = 1 := fun q => by rw [hu, (unlike_flip z z q).1 rfl]; simp [unlike]
  choose τ hτ using fun q => Finset.card_eq_one.1 (one q)
  have at_ : ∀ q i, f (e q) i = if i = τ q then !f z i else f z i := fun q i => by
    have := Finset.ext_iff.1 (hτ q) i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
    split_ifs with c
    · have := this.2 c; revert this; cases f z i <;> cases f (e q) i <;> simp
    · have := mt this.1 c; push Not at this; exact this.symm
  have as_flip : ∀ q, f (e q) = Function.update (f z) (τ q) (!f z (τ q)) := fun q => by
    funext i; rw [at_]; by_cases c : i = τ q
    · subst c; simp
    · simp [c]
  have inj : Function.Injective τ := fun q q' c => by
    have : f (e q) = f (e q') := by rw [as_flip, as_flip, c]
    have : e q = e q' := same_all.1 (by rw [← h, this]; exact same_all.2 rfl)
    by_contra ne
    have := congrFun this q; simp [e, z, ne] at this
  let ρ := (Equiv.ofBijective τ ⟨inj, Finite.injective_iff_surjective.1 inj⟩).symm
  refine ⟨ρ, f z, fun o i => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, τ q = i := Finite.injective_iff_surjective.1 inj i
  have r : ρ (τ q) = q := Equiv.ofBijective_symm_apply_apply τ _ q
  rw [r]
  have d1 := hu o (e q); have d0 := hu o z
  rw [as_flip] at d1
  have L := unlike_flip (f o) (f z) (τ q); have R := unlike_flip o z q
  by_cases c : o q = z q
  · have r1 := R.1 c
    by_cases c' : f o (τ q) = f z (τ q)
    · rw [c', c]; simp [z]
    · have := L.2 c'; change unlike o (e q) = _ at r1; omega
  · have r1 := R.2 c
    have oq : o q = true := by simpa [z] using c
    by_cases c' : f o (τ q) = f z (τ q)
    · have := L.1 c'; change unlike o (e q) + 1 = _ at r1; omega
    · rw [oq]; revert c'; cases f o (τ q) <;> cases f z (τ q) <;> simp

theorem go_append (w w' : List C.Step) (x : C.X) : C.go (w ++ w') x = C.go w' (C.go w x) := by simp [System.go]

theorem go_keeps (h : NothingLost C) (w : List C.Step) (x y : C.X) : same (C.reads (C.go w x)) (C.reads (C.go w y)) = same (C.reads x) (C.reads y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons s w ih => exact (ih _ _).trans (h s x y)

theorem go_with (w : List C.Step) (h1 : NothingLost C) (hw : GoesWithAll C w) (v : List C.Step) (x : C.X) : C.reads (C.go w (C.go v x)) = C.reads (C.go v (C.go w x)) := by
  have cong : ∀ (u : List C.Step) {a b : C.X}, C.reads a = C.reads b → C.reads (C.go u a) = C.reads (C.go u b) := fun u a b e =>
    same_all.1 (by rw [go_keeps h1, e]; exact same_all.2 rfl)
  induction v generalizing x with
  | nil => rfl
  | cons s v ih => show C.reads (C.go w (C.go v (C.does s x))) = C.reads (C.go v (C.does s (C.go w x))); rw [ih]; exact cong v (hw s x)

/-- **Any steps rearrange the marks, each turned over or not** -/
theorem steps_rearrange (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (w : List C.Step) : ∃ (ρ : Equiv.Perm S) (t : S → Bool), ∀ x i, C.reads (C.go w x) i = xor (C.reads x (ρ i)) (t i) := by
  choose s hs using every
  obtain ⟨ρ, t, h⟩ := rearranges (fun o => C.reads (C.go w (s o))) fun o o' => by rw [go_keeps h1, hs, hs]
  refine ⟨ρ, t, fun x i => ?_⟩
  have : C.reads (C.go w x) = C.reads (C.go w (s (C.reads x))) := same_all.1 (by rw [go_keeps h1, hs]; exact same_all.2 rfl)
  rw [this]; exact h _ i

theorem every_reading (h2 : AllReached C) (o : S → Bool) : ∃ x, C.reads x = o := by obtain ⟨⟨x⟩, h⟩ := h2; obtain ⟨w, e⟩ := h x o; exact ⟨_, e⟩

end Forcing
#print axioms Forcing.steps_rearrange
