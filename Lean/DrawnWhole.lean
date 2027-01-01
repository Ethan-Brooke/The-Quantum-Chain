/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NothingLeftOut
import DrawnFree

/-!
# The drawing and what is true of the page, together

`the_six_and_the_nine`, in `NothingLeftOut`, collects what is shown of one page. This file adds that the same page is drawn in marks (`DrawnFree`).
-/
set_option autoImplicit false
namespace Minimal.Marks
open Minimal.Stages (Movers)

/-- **the page of the twenty results and of the nine sentences (`MinimalNine`) is drawn in marks.** Whatever lines are crossed, in marks it comes to the page that the model says and to no other, in any order of redrawing. And the ways that the marks can stand still are the pages -/
theorem drawn_with_the_new_rule [Movers] (n : ℕ) :
    (∀ (w : List (Line n (Movers.many (n + 1)))) (P : Page n) (z : Mk n (Movers.many (n + 1)) → Bool),
      Through (Movers.mv (n + 1)) (w.flatMap stages) (rest (Movers.mv (n + 1)) P) z ↔ z = rest (Movers.mv (n + 1)) (Minimal.run (Movers.mv (n + 1)) w P)) ∧
    ∀ z : Mk n (Movers.many (n + 1)) → Bool, redrawn (Movers.mv (n + 1)) atRest z = z ↔ ∃ P : Page n, z = rest (Movers.mv (n + 1)) P :=
  ⟨fun w P z => any_run _ w P z, fun z => at_rest_exactly _ z⟩

/-- **the whole of it:** the drawing, and all that `the_six_and_the_nine` says -/
theorem the_whole_in_marks [Movers] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : type_of% (drawn_with_the_new_rule n) ∧ type_of% (the_six_and_the_nine m n hm hn) :=
  ⟨drawn_with_the_new_rule n, the_six_and_the_nine m n hm hn⟩

end Minimal.Marks
#print axioms Minimal.Marks.drawn_with_the_new_rule
#print axioms Minimal.Marks.the_whole_in_marks
