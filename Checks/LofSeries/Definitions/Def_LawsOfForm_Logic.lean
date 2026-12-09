import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace LawsOfForm

def stroke (a b : Expr) : Expr := .cross (.beside a b)
def prime (a : Expr) : Expr := stroke a a

inductive Proposition where
  | atom : Nat → Proposition
  | neg : Proposition → Proposition
  | disj : Proposition → Proposition → Proposition
  | conj : Proposition → Proposition → Proposition
  | implies : Proposition → Proposition → Proposition
  deriving DecidableEq, Repr

def truth (ρ : Nat → Bool) : Proposition → Bool
  | .atom x => ρ x
  | .neg p => !(truth ρ p)
  | .disj p q => truth ρ p || truth ρ q
  | .conj p q => truth ρ p && truth ρ q
  | .implies p q => !(truth ρ p) || truth ρ q

def encode : Proposition → Expr
  | .atom x => .var x
  | .neg p => .cross (encode p)
  | .disj p q => .beside (encode p) (encode q)
  | .conj p q => .cross (.beside (.cross (encode p)) (.cross (encode q)))
  | .implies p q => .beside (.cross (encode p)) (encode q)

def InclusionChain {α : Type} (n : Nat) (classes : Fin (n + 1) → α → Prop) : Prop :=
  ∀ i : Fin n, ∀ x : α, classes i.castSucc x → classes i.succ x

end LawsOfForm
