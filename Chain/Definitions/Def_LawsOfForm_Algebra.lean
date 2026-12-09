import Definitions.Def_LawsOfForm_Arithmetic
import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace LawsOfForm

inductive Expr where
  | blank : Expr
  | var : Nat → Expr
  | cross : Expr → Expr
  | beside : Expr → Expr → Expr
  deriving DecidableEq, Repr

def eMarked : Expr := .cross .blank

def join : List Expr → Expr
  | [] => .blank
  | a :: rest => .beside a (join rest)

def subst (σ : Nat → Expr) : Expr → Expr
  | .blank => .blank
  | .var x => σ x
  | .cross a => .cross (subst σ a)
  | .beside a b => .beside (subst σ a) (subst σ b)

def replaceVar (x : Nat) (v : Expr) : Expr → Expr :=
  subst (fun y => if y = x then v else .var y)

def eval (ρ : Nat → Bool) : Expr → Bool
  | .blank => false
  | .var x => ρ x
  | .cross a => !(eval ρ a)
  | .beside a b => eval ρ a || eval ρ b

def embed : Form → Expr
  | .blank => .blank
  | .cross a => .cross (embed a)
  | .beside a b => .beside (embed a) (embed b)

def positionL (a : Expr) : Expr := .cross (.beside (.cross a) a)

def transpositionL (a b r : Expr) : Expr :=
  .cross (.beside (.cross (.beside a r)) (.cross (.beside b r)))

def transpositionR (a b r : Expr) : Expr :=
  .beside (.cross (.beside (.cross a) (.cross b))) r

inductive AlgebraBy (position transposition : Bool) : Expr → Expr → Prop where
  | refl (a : Expr) : AlgebraBy position transposition a a
  | symm {a b : Expr} : AlgebraBy position transposition a b → AlgebraBy position transposition b a
  | trans {a b c : Expr} : AlgebraBy position transposition a b → AlgebraBy position transposition b c → AlgebraBy position transposition a c
  | assoc (a b c : Expr) : AlgebraBy position transposition (.beside (.beside a b) c) (.beside a (.beside b c))
  | comm (a b : Expr) : AlgebraBy position transposition (.beside a b) (.beside b a)
  | unit (a : Expr) : AlgebraBy position transposition (.beside .blank a) a
  | cross {a b : Expr} : AlgebraBy position transposition a b → AlgebraBy position transposition (.cross a) (.cross b)
  | left {a b : Expr} (c : Expr) : AlgebraBy position transposition a b → AlgebraBy position transposition (.beside a c) (.beside b c)
  | right (a : Expr) {b c : Expr} : AlgebraBy position transposition b c → AlgebraBy position transposition (.beside a b) (.beside a c)
  | position_rule (h : position = true) (a : Expr) : AlgebraBy position transposition (positionL a) .blank
  | transposition_rule (h : transposition = true) (a b r : Expr) : AlgebraBy position transposition (transpositionL a b r) (transpositionR a b r)
  | replacement (σ : Nat → Expr) {a b : Expr} : AlgebraBy position transposition a b → AlgebraBy position transposition (subst σ a) (subst σ b)

def Algebra : Expr → Expr → Prop := AlgebraBy true true

def Valid (a b : Expr) : Prop := ∀ ρ : Nat → Bool, eval ρ a = eval ρ b

end LawsOfForm
