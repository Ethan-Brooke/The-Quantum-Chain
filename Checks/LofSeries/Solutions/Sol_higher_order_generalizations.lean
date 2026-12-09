import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Canonical



set_option autoImplicit false

namespace LawsOfForm.HigherProof
theorem map_eq (ρ : Nat → Bool) (f g : Expr → Expr) (h : ∀ a, eval ρ (f a) = eval ρ (g a)) (xs : List Expr) :
    eval ρ (join (xs.map f)) = eval ρ (join (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map, join, eval, h a, ih]
theorem map_zero (ρ : Nat → Bool) (f : Expr → Expr) (h : ∀ a, eval ρ (f a) = false) (xs : List Expr) :
    eval ρ (join (xs.map f)) = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map, join, eval, h a, ih, Bool.false_or]
theorem context_eq (ρ : Nat → Bool) (a b : Expr) (h : eval ρ a = eval ρ b) (c : ExprContext) :
    eval ρ (fill c a) = eval ρ (fill c b) := by
  induction c with
  | hole => exact h
  | cross c ih => simp only [fill, eval, ih]
  | left c e ih => simp only [fill, eval, ih]
  | right e c ih => simp only [fill, eval, ih]
end LawsOfForm.HigherProof
open LawsOfForm

theorem solution  :
  (∀ (xs : List Expr) (r : Expr), Algebra (.beside (.cross (join (xs.map Expr.cross))) r) (.cross (join (xs.map (fun a => Expr.cross (.beside a r)))))) ∧
  (∀ (xs : List Expr) (a r : Expr), Algebra (.cross (.beside (.cross a) (join (xs.map (fun b => Expr.cross (.beside b r)))))) (.beside (.cross (.beside (.cross a) (join (xs.map Expr.cross)))) (.cross (.beside (.cross a) (.cross r))))) ∧
  (∀ (as xs : List Expr) (r : Expr), Algebra (.cross (.beside (join (as.map (fun a => Expr.cross (.beside (.cross a) (.cross r))))) (join (xs.map (fun x => Expr.cross (.beside (.cross x) r)))))) (.beside (.cross (.beside (.cross r) (join as))) (.cross (.beside r (join xs))))) ∧
  (∀ (context : ExprContext) (x g : Expr), Algebra (.beside (fill context (.beside x g)) g) (.beside (fill context x) g)) := by
  open LawsOfForm.HigherProof in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xs r
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    cases hr : eval ρ r with
    | false =>
        have h := map_eq ρ (fun a => Expr.cross (.beside a r)) Expr.cross (by intro a; simp [eval, hr]) xs
        simp only [eval, hr, Bool.or_false]
        rw [h]
    | true =>
        have h := map_zero ρ (fun a => Expr.cross (.beside a r)) (by intro a; simp [eval, hr]) xs
        simp [eval, hr, h]
  · intro xs a r
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    cases hr : eval ρ r with
    | false =>
        have h := map_eq ρ (fun b => Expr.cross (.beside b r)) Expr.cross (by intro b; simp [eval, hr]) xs
        simp [eval, hr, h]
    | true =>
        have h := map_zero ρ (fun b => Expr.cross (.beside b r)) (by intro b; simp [eval, hr]) xs
        simp only [eval, hr, h]
        cases eval ρ a <;> cases eval ρ (join (xs.map Expr.cross)) <;> decide
  · intro as xs r
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    cases hr : eval ρ r with
    | false =>
        have ha := map_zero ρ (fun a => Expr.cross (.beside (.cross a) (.cross r))) (by intro a; simp [eval, hr]) as
        have hx := map_eq ρ (fun x => Expr.cross (.beside (.cross x) r)) id (by intro x; simp [eval, hr]) xs
        simp only [List.map_id] at hx
        simp [eval, hr, ha, hx]
    | true =>
        have ha := map_eq ρ (fun a => Expr.cross (.beside (.cross a) (.cross r))) id (by intro a; simp [eval, hr]) as
        have hx := map_zero ρ (fun x => Expr.cross (.beside (.cross x) r)) (by intro x; simp [eval, hr]) xs
        simp only [List.map_id] at ha
        simp [eval, hr, ha, hx]
  · intro c x g
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    cases hg : eval ρ g with
    | false =>
        have h := context_eq ρ (.beside x g) x (by simp [eval, hg]) c
        simpa only [eval, hg, Bool.or_false] using h
    | true => simp [eval, hg]

#print axioms solution
