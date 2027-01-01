/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Mathlib.Data.List.Basic

/-!
**The mark, from the two laws.**

Spencer-Brown's calculus has one mark and two laws. To call again is to call: two marks side by side are one. To cross again is not to cross: a mark with a mark alone under it is nothing drawn. Here it is shown what they make of any mark with anything under it, and that there is no choice in it. All else in this folder uses the mark by `cross` alone.
-/

set_option autoImplicit false

namespace Mark

/-- **what can be drawn:** nothing, a mark with something under it, and two things side by side -/
inductive Form where
  | blank
  | mark (f : Form)
  | beside (f g : Form)

open Form

/-- **the same, by the two laws.** What is drawn may be changed in any part. Nothing drawn beside a thing is no change, and side by side has no order -/
inductive Same : Form → Form → Prop
  | refl (f) : Same f f
  | symm {f g} : Same f g → Same g f
  | trans {f g h} : Same f g → Same g h → Same f h
  | under {f g} : Same f g → Same (mark f) (mark g)
  | parts {f f' g g'} : Same f f' → Same g g' → Same (beside f g) (beside f' g')
  | nothing (f) : Same (beside blank f) f
  | order (f g) : Same (beside f g) (beside g f)
  | group (f g h) : Same (beside (beside f g) h) (beside f (beside g h))
  | calling : Same (beside (mark blank) (mark blank)) (mark blank)
  | crossing : Same (mark (mark blank)) blank

/-- marked, or not -/
def value : Form → Bool
  | blank => false
  | mark f => !value f
  | beside f g => value f || value g

theorem same_value {f g : Form} (h : Same f g) : value f = value g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | under _ ih => simp [value, ih]
  | parts _ _ h1 h2 => simp [value, h1, h2]
  | nothing => simp [value]
  | order f g => simp [value, Bool.or_comm]
  | group f g h => simp [value, Bool.or_assoc]
  | calling => rfl
  | crossing => rfl

/-- the mark with nothing under it, or nothing drawn -/
def simple : Bool → Form
  | true => mark blank
  | false => blank

/-- **1. Whatever is drawn comes, by the two laws, to a mark or to nothing** -/
theorem it_comes_to_one : ∀ f : Form, Same f (simple (value f))
  | blank => .refl _
  | mark f => by
    refine (Same.under (it_comes_to_one f)).trans ?_
    show Same (mark (simple (value f))) (simple (!value f))
    cases value f
    · exact .refl _
    · exact .crossing
  | beside f g => by
    refine (Same.parts (it_comes_to_one f) (it_comes_to_one g)).trans ?_
    show Same (beside (simple (value f)) (simple (value g))) (simple (value f || value g))
    cases value f <;> cases value g
    · exact .nothing _
    · exact .nothing _
    · exact (Same.order _ _).trans (.nothing _)
    · exact .calling

/-- **2. And never to both.** Two drawings are the same by the two laws exactly when both are marked or neither is -/
theorem the_two_laws (f g : Form) : Same f g ↔ value f = value g :=
  ⟨same_value, fun h => (it_comes_to_one f).trans (h ▸ (it_comes_to_one g).symm)⟩

theorem a_mark_is_not_nothing : ¬ Same (mark blank) blank := fun h => absurd (same_value h) (by decide)

/-- some things side by side -/
def row (l : List Form) : Form := l.foldr beside blank

/-- **a mark with some things under it:** marked exactly when none of them is -/
def cross (l : List Bool) : Bool := !l.any id

/-- **3. That is what the two laws make of a mark with a row of things under it** -/
theorem cross_is (l : List Form) : value (mark (row l)) = cross (l.map value) := by
  have : value (row l) = (l.map value).any id := by
    induction l with
    | nil => rfl
    | cons f l ih => show (value f || value (row l)) = _; rw [ih]; rfl
  show (!value (row l)) = _; rw [this]; rfl

/-- **4. And there is no other way to say it.** Any telling of drawings by yes and no that the two laws leave alone, and that says yes to the mark and no to nothing, is this one -/
theorem there_is_no_other (v : Form → Bool) (h : ∀ f g, Same f g → v f = v g) (h0 : v blank = false) (h1 : v (mark blank) = true) : v = value :=
  funext fun f => (h _ _ (it_comes_to_one f)).trans (by cases value f; exacts [h0, h1])

theorem cross_false {l : List Bool} : cross l = false ↔ ∃ b ∈ l, b = true := by simp [cross]
theorem cross_true {l : List Bool} : cross l = true ↔ ∀ b ∈ l, b = false := by simp [cross]

end Mark
#print axioms Mark.it_comes_to_one
#print axioms Mark.the_two_laws
#print axioms Mark.a_mark_is_not_nothing
#print axioms Mark.cross_is
#print axioms Mark.there_is_no_other
