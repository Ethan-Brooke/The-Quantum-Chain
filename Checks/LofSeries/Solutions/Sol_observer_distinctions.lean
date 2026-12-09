
import Definitions.Def_LawsOfForm_Observer

set_option autoImplicit false

open LawsOfForm


theorem solution (i j : Fin 4) (h : i ≠ j) :
  ∃ ρ : Nat → Bool, eval ρ (observerView i (.var 0) (.var 1) (.var 2)) ≠ eval ρ (observerView j (.var 0) (.var 1) (.var 2)) := by
  have finite_check : ∀ i j : Fin 4, i ≠ j → ∃ a b c : Bool,
      eval (fun n => if n = 0 then a else if n = 1 then b else c)
        (observerView i (.var 0) (.var 1) (.var 2)) ≠
      eval (fun n => if n = 0 then a else if n = 1 then b else c)
        (observerView j (.var 0) (.var 1) (.var 2)) := by decide
  obtain ⟨a, b, c, hval⟩ := finite_check i j h
  exact ⟨fun n => if n = 0 then a else if n = 1 then b else c, hval⟩

#print axioms solution
