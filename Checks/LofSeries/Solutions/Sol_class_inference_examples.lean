
import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

open LawsOfForm


theorem solution  :
  (∀ {α : Type} (F G L : α → Prop),
    ((∀ x, F x → G x) ∧ (∀ x, G x ∧ L x → F x) ∧ (∀ x, ¬ (L x ∧ F x))) ↔
    ((∀ x, F x → G x) ∧ (∀ x, ¬ (G x ∧ L x)))) ∧
  (∀ {α : Type} (A B C : α → Prop),
    ((∀ x, A x → B x) → (∃ x, A x ∧ ¬ C x) → ∃ x, B x ∧ ¬ C x) ∧
    ((∀ x, B x → C x) → (∃ x, A x ∧ ¬ C x) → ∃ x, A x ∧ ¬ B x)) ∧
  (∃ A B C : Bool → Prop, (∃ x, A x ∧ B x) ∧ (∃ x, B x ∧ C x) ∧ ¬ (∃ x, A x ∧ C x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α F G L
    constructor
    · rintro ⟨hFG, hGLF, hLF⟩
      exact ⟨hFG, fun x hx => hLF x ⟨hx.2, hGLF x hx⟩⟩
    · rintro ⟨hFG, hGL⟩
      exact ⟨hFG, fun x hx => (hGL x hx).elim,
        fun x hx => hGL x ⟨hFG x hx.2, hx.1⟩⟩
  · intro α A B C
    constructor
    · rintro h ⟨x, ha, hnc⟩
      exact ⟨x, h x ha, hnc⟩
    · rintro h ⟨x, ha, hnc⟩
      exact ⟨x, ha, fun hb => hnc (h x hb)⟩
  · refine ⟨(fun x => x = false), (fun _ => True), (fun x => x = true),
      ⟨false, rfl, trivial⟩, ⟨true, trivial, rfl⟩, ?_⟩
    rintro ⟨x, hx, hy⟩
    exact Bool.false_ne_true (hx.symm.trans hy)

#print axioms solution
