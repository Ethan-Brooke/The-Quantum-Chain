import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

namespace AshbyCybernetics

def ColumnInjective {D R E : Type*} (T : D → R → E) : Prop :=
 ∀ r, Function.Injective (fun d => T d r)

def outcomes {D R E : Type*} [Fintype D] [DecidableEq E]
 (T : D → R → E) (ρ : D → R) : Finset E :=
 Finset.univ.image (fun d => T d (ρ d))

def Regulates {D R E : Type*} (T : D → R → E) (ρ : D → R)
 (A : Set E) : Prop :=
 ∀ d, T d (ρ d) ∈ A

def ColumnMultiplicityAtMost {D R E : Type*} [Fintype D] [DecidableEq E]
 (T : D → R → E) (k : ℕ) : Prop :=
 ∀ r e, (Finset.univ.filter (fun d => T d r = e)).card ≤ k

end AshbyCybernetics
