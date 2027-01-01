/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OwnMoments

/-!
**What one meeting with each of two strips can tell.**
A device meets a strip once and finds one of its two outputs marked or not. It has met neither the strip nor the reference before. So nothing says at which of the strip's own moments they meet, and nothing says how far the strips stand from the reference. All these cases are counted alike.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)

/-- one output of a strip, the first or the second -/
def shown (i : Bool) (p : Bool × Bool) : Bool := if i then p.1 else p.2

/-- in how many cases the output is found marked, of `4` for each moment of the strip -/
def found (i : Bool) (X : List (Bool × Bool)) : ℕ := (X.map fun x => (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = true).card).sum
/-- in how many cases two strips are found alike, of `4` for each moment of the one with each moment of the other -/
def alikeIn (i j : Bool) (X Y : List (Bool × Bool)) : ℕ := (X.map fun x => (Y.map fun y => (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = shown j (turn^[g.val] y)).card).sum).sum
/-- the number of a strip: its own moments added up -/
noncomputable def number (X : List (Bool × Bool)) : ℂ := (X.map val).sum

/-- **One meeting tells nothing.** Whatever the strip has been through, the output is found marked in exactly half of the cases -/
theorem one_meeting_tells_nothing (i : Bool) (X : List (Bool × Bool)) : found i X = 2 * X.length := by
  have h : ∀ (i : Bool) (x : Bool × Bool), (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = true).card = 2 := by decide
  induction X with
  | nil => rfl
  | cons x X ih => simp only [found, List.map_cons, List.sum_cons, h, List.length_cons] at ih ⊢; omega

theorem same_output (i : Bool) (x y : Bool × Bool) : ((Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = shown i (turn^[g.val] y)).card : ℝ) = 2 + (star (val x) * val y).re := by
  have h : (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = shown i (turn^[g.val] y)).card = if x = y then 4 else if x = turn (turn y) then 0 else 2 := by revert i x y; decide
  rw [h]; rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [turn, val] <;> norm_num

theorem other_output (x y : Bool × Bool) : ((Finset.univ.filter fun g : Fin 4 => shown true (turn^[g.val] x) = shown false (turn^[g.val] y)).card : ℝ) = 2 + (star (val x) * val y).im := by
  have h : (Finset.univ.filter fun g : Fin 4 => shown true (turn^[g.val] x) = shown false (turn^[g.val] y)).card = if y = turn x then 4 else if x = turn y then 0 else 2 := by revert x y; decide
  rw [h]; rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [turn, val] <;> norm_num

theorem number_cons (x : Bool × Bool) (X : List (Bool × Bool)) : number (x :: X) = val x + number X := by simp [number]

theorem added (f : ℂ → ℝ) (f0 : f 0 = 0) (fa : ∀ z w, f (z + w) = f z + f w) (c : (Bool × Bool) → (Bool × Bool) → ℕ) (h : ∀ x y, (c x y : ℝ) = 2 + f (star (val x) * val y)) (X Y : List (Bool × Bool)) :
    (((X.map fun x => (Y.map fun y => c x y).sum).sum : ℕ) : ℝ) = 2 * X.length * Y.length + f (star (number X) * number Y) := by
  have row : ∀ x, (((Y.map fun y => c x y).sum : ℕ) : ℝ) = 2 * Y.length + f (star (val x) * number Y) := fun x => by
    induction Y with
    | nil => simp [number, f0]
    | cons y Y ih =>
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ih, h, number_cons, mul_add, fa, List.length_cons]; push_cast; ring
  induction X with
  | nil => simp [number, f0]
  | cons x X ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, row, ih, number_cons, star_add, add_mul, fa, List.length_cons]; push_cast; ring

/-- **One meeting with each of two strips tells the product of their numbers,** the one turned over, and how many moments each has had. The like outputs give its first part and the unlike ones its second. Nothing else is in it: not the order of the moments, not the numbers themselves, not how they stand to the reference -/
theorem one_meeting_each (X Y : List (Bool × Bool)) :
    (∀ i, (alikeIn i i X Y : ℝ) = 2 * X.length * Y.length + (star (number X) * number Y).re) ∧ (alikeIn true false X Y : ℝ) = 2 * X.length * Y.length + (star (number X) * number Y).im :=
  ⟨fun i => added Complex.re rfl (fun _ _ => rfl) _ (same_output i) X Y, added Complex.im rfl (fun _ _ => rfl) _ other_output X Y⟩

/-- so two pasts with as many moments tell the same exactly when they have the same product -/
theorem tells_the_product (X Y X' Y' : List (Bool × Bool)) (hx : X.length = X'.length) (hy : Y.length = Y'.length) :
    alikeIn true true X Y = alikeIn true true X' Y' ∧ alikeIn true false X Y = alikeIn true false X' Y' ↔ star (number X) * number Y = star (number X') * number Y' := by
  have a := one_meeting_each X Y; have b := one_meeting_each X' Y'
  constructor
  · rintro ⟨h, k⟩
    have p : (alikeIn true true X Y : ℝ) = alikeIn true true X' Y' := by rw [h]
    have q : (alikeIn true false X Y : ℝ) = alikeIn true false X' Y' := by rw [k]
    rw [a.1, b.1, hx, hy] at p; rw [a.2, b.2, hx, hy] at q
    exact Complex.ext (by linarith) (by linarith)
  · intro h
    constructor
    · have : (alikeIn true true X Y : ℝ) = alikeIn true true X' Y' := by rw [a.1, b.1, hx, hy, h]
      exact_mod_cast this
    · have : (alikeIn true false X Y : ℝ) = alikeIn true false X' Y' := by rw [a.2, b.2, hx, hy, h]
      exact_mod_cast this

/-- **At a distance.** What the two ends hold is, for each strip of the one with each strip of the other, how the two stand. A step at the one end turns its side of all of these at once. For the other end nothing is changed: two of its strips are found alike in just as many cases -/
theorem the_other_end (i j : Bool) (X Y : List (Bool × Bool)) : alikeIn i j (X.map turn) (Y.map turn) = alikeIn i j X Y := by
  have h : ∀ (i j : Bool) (x y : Bool × Bool), (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] (turn x)) = shown j (turn^[g.val] (turn y))).card = (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = shown j (turn^[g.val] y)).card := by decide
  simp only [alikeIn, List.map_map, Function.comp_def, h]

/-- **It is still too sharp.** One strip has had one moment and the other `k`, always at one place. Then one meeting with each tells for certain whether they stand the same way or opposite -/
theorem still_too_sharp (k : ℕ) (x : Bool × Bool) : alikeIn true true [x] (List.replicate k x) = 4 * k ∧ alikeIn true true [x] (List.replicate k (turn (turn x))) = 0 := by
  have h : ∀ x : Bool × Bool, (Finset.univ.filter fun g : Fin 4 => shown true (turn^[g.val] x) = shown true (turn^[g.val] x)).card = 4 ∧ (Finset.univ.filter fun g : Fin 4 => shown true (turn^[g.val] x) = shown true (turn^[g.val] (turn (turn x)))).card = 0 := by decide
  simp only [alikeIn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate, List.sum_replicate, (h x).1, (h x).2, smul_eq_mul, mul_zero, add_zero]
  exact ⟨mul_comm _ _, trivial⟩

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.one_meeting_tells_nothing
#print axioms Minimal.Stages.Own.one_meeting_each
#print axioms Minimal.Stages.Own.tells_the_product
#print axioms Minimal.Stages.Own.the_other_end
#print axioms Minimal.Stages.Own.still_too_sharp
