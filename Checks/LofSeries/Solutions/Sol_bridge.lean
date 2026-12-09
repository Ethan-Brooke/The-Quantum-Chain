import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Algebra



set_option autoImplicit false

namespace LawsOfForm.BridgeProof
theorem same (ρ : Nat → Bool) (x : Nat) (v : Expr) (hv : eval ρ v = ρ x) (e : Expr) :
    eval ρ (replaceVar x v e) = eval ρ e := by
  unfold replaceVar
  induction e with
  | blank => rfl
  | var y =>
      by_cases h : y = x
      · subst y; simpa [subst, eval] using hv
      · simp [subst, eval, h]
  | cross a ih => simp only [subst, eval, ih]
  | beside a b iha ihb => simp only [subst, eval, iha, ihb]
end LawsOfForm.BridgeProof
open LawsOfForm

theorem solution (a b : Expr) (x : Nat) :
  Algebra (replaceVar x .blank a) (replaceVar x .blank b) →
  Algebra (replaceVar x eMarked a) (replaceVar x eMarked b) → Algebra a b := by
  intro h0 h1
  apply (LawsOfForm.algebraic_completeness _ _).2
  intro ρ
  cases hx : ρ x with
  | false =>
      have h := (LawsOfForm.algebraic_completeness _ _).1 h0 ρ
      have hv : eval ρ .blank = ρ x := hx.symm
      simpa only [LawsOfForm.BridgeProof.same ρ x .blank hv] using h
  | true =>
      have h := (LawsOfForm.algebraic_completeness _ _).1 h1 ρ
      have hv : eval ρ eMarked = ρ x := hx.symm
      simpa only [LawsOfForm.BridgeProof.same ρ x eMarked hv] using h

#print axioms solution
