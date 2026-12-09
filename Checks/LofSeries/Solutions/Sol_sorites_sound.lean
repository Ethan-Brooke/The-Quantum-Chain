
import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

open LawsOfForm


theorem solution {α : Type} (n : Nat) (classes : Fin (n + 1) → α → Prop) (h : InclusionChain n classes) :
  (∀ x : α, classes 0 x → classes (Fin.last n) x) ∧
  (∀ P : α → Prop, (∃ x : α, classes 0 x ∧ P x) → ∃ x : α, classes (Fin.last n) x ∧ P x) := by
  have carry (i : Fin (n + 1)) : ∀ x : α, classes 0 x → classes i x := by
    induction i using Fin.induction with
    | zero => exact fun _ hx => hx
    | succ i ih => exact fun x hx => h i x (ih x hx)
  refine ⟨carry (Fin.last n), ?_⟩
  intro P hx
  obtain ⟨x, hc, hp⟩ := hx
  exact ⟨x, carry (Fin.last n) x hc, hp⟩

#print axioms solution
