import Definitions.Def_LawsOfForm_Algebra



set_option autoImplicit false

set_option autoImplicit false
namespace LawsOfForm.Proof

def interp (c : Bool → Bool) (ρ : Nat → Bool) : Expr → Bool
  | .blank => false
  | .var x => ρ x
  | .cross a => c (interp c ρ a)
  | .beside a b => interp c ρ a || interp c ρ b

theorem interp_subst (c : Bool → Bool) (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    interp c ρ (subst σ e) = interp c (fun n => interp c ρ (σ n)) e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [subst, interp, ih]
  | beside a b iha ihb => simp only [subst, interp, iha, ihb]

theorem model_sound (c : Bool → Bool) (p t : Bool)
    (hp : p = true → ∀ a, c (c a || a) = false)
    (ht : t = true → ∀ a b r, c (c (a || r) || c (b || r)) = (c (c a || c b) || r))
    {a b : Expr} (h : AlgebraBy p t a b) : ∀ ρ, interp c ρ a = interp c ρ b := by
  induction h with
  | refl => intro ρ; rfl
  | symm h ih => intro ρ; exact (ih ρ).symm
  | trans h k ih ik => intro ρ; exact (ih ρ).trans (ik ρ)
  | assoc a b d => intro ρ; simp only [interp, Bool.or_assoc]
  | comm a b => intro ρ; simp only [interp, Bool.or_comm]
  | unit a => intro ρ; simp only [interp, Bool.false_or]
  | cross h ih => intro ρ; simp only [interp, ih]
  | left d h ih => intro ρ; simp only [interp, ih]
  | right a h ih => intro ρ; simp only [interp, ih]
  | position_rule h a => intro ρ; exact hp h _
  | transposition_rule h a b r => intro ρ; exact ht h _ _ _
  | replacement σ h ih => intro ρ; simp only [interp_subst]; exact ih _

theorem interp_not (ρ : Nat → Bool) (e : Expr) : interp Bool.not ρ e = eval ρ e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [interp, eval, ih]
  | beside a b iha ihb => simp only [interp, eval, iha, ihb]

theorem sound {a b : Expr} (h : Algebra a b) : Valid a b := by
  have hp : ∀ a : Bool, (!(!a || a)) = false := by decide
  have ht : ∀ a b r : Bool, (!(!(a || r) || !(b || r))) = (!(!a || !b) || r) := by decide
  intro ρ
  simpa only [interp_not] using model_sound Bool.not true true (fun _ => hp) (fun _ => ht) h ρ

theorem eval_subst (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    eval ρ (subst σ e) = eval (fun n => eval ρ (σ n)) e := by
  simpa only [interp_not] using interp_subst Bool.not ρ σ e

end LawsOfForm.Proof
open LawsOfForm

theorem solution  :
  (¬ AlgebraBy true false (transpositionL (.var 0) (.var 1) (.var 2)) (transpositionR (.var 0) (.var 1) (.var 2))) ∧
  (¬ AlgebraBy false true (positionL (.var 0)) .blank) := by
  constructor
  · intro h
    have hp : ∀ a : Bool, (fun _ : Bool => false) ((fun _ : Bool => false) a || a) = false := by decide
    have ht : false = true → ∀ a b r : Bool, false = (false || r) := by intro h; cases h
    have hh := LawsOfForm.Proof.model_sound (fun _ => false) true false (fun _ => hp) ht h (fun _ => true)
    change false = true at hh
    cases hh
  · intro h
    have hp : false = true → ∀ a : Bool, (a || a) = false := by intro h; cases h
    have ht : ∀ a b r : Bool, ((a || r) || (b || r)) = ((a || b) || r) := by decide
    have hh := LawsOfForm.Proof.model_sound id false true hp (fun _ => ht) h (fun _ => true)
    change true = false at hh
    cases hh

#print axioms solution
