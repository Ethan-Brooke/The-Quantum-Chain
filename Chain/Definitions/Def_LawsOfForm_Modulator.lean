import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace LawsOfForm

def nor2 (a b : Bool) : Bool := !(a || b)
def nor3 (a b c : Bool) : Bool := !(a || b || c)

def eightStep (a : Bool) (s : Fin 8 → Bool) : Fin 8 → Bool := fun i =>
  match i.val with
  | 0 => nor2 a (s 7)
  | 1 => nor2 (s 0) (s 2)
  | 2 => nor2 (s 0) (s 3)
  | 3 => nor2 (s 2) (s 4)
  | 4 => nor2 a (s 6)
  | 5 => nor2 (s 4) (s 3)
  | 6 => nor2 (s 1) (s 7)
  | _ => nor2 (s 6) (s 5)

def sixStep (a : Bool) (s : Fin 6 → Bool) : Fin 6 → Bool := fun i =>
  match i.val with
  | 0 => nor3 (s 1) (s 2) (s 3)
  | 1 => nor3 a (s 0) (s 2)
  | 2 => nor3 a (s 1) (s 3)
  | 3 => nor3 (s 1) (s 2) (s 5)
  | 4 => nor3 (s 1) (s 3) (s 5)
  | _ => nor3 (s 2) (s 3) (s 4)

def settle {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (a : Bool) : Nat → (Fin n → Bool) → Fin n → Bool
  | 0, s => s
  | k + 1, s => step a (settle step a k s)

def sampledTrace {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (hold : Nat) (initial : Fin n → Bool) : Nat → Fin n → Bool
  | 0 => initial
  | k + 1 => settle step (decide (k % 2 = 0)) hold (sampledTrace step hold initial k)

def tickTrace {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (hold : Nat) (initial : Fin n → Bool) : Nat → Fin n → Bool
  | 0 => initial
  | t + 1 => step (decide ((t / hold) % 2 = 0)) (tickTrace step hold initial t)

end LawsOfForm
