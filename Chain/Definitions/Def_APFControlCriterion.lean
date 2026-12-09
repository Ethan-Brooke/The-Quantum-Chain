import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.Basic

/-!
Ordinary mathematical control criterion, selected 2026-09-13.
No physical protocol, executable selector, price, or APF input reduction is claimed.
`W u` is an arbitrary response relation. A physical interpretation must separately
supply its original task, observation, available actions, and success semantics.
-/

namespace APFControlCriterion

universe u r m

abbrev Attained {U : Type u} {M : Type m} (e : U → M) := Set.range e

def observed {U : Type u} {M : Type m} (e : U → M) (x : U) : Attained e :=
 ⟨e x, ⟨x, rfl⟩⟩

def HasPolicy {U : Type u} {R : Type r} {M : Type m}
 (e : U → M) (W : U → Set R) : Prop :=
 ∃ policy : Attained e → R, ∀ x, policy (observed e x) ∈ W x

def WholeFiberCompatible {U : Type u} {R : Type r} {M : Type m}
 (e : U → M) (W : U → Set R) : Prop :=
 ∀ record : Attained e, ∃ response : R,
 ∀ x : U, e x = record.val → response ∈ W x

def emptyObservation : Empty → Bool := Empty.elim

def threeResponses (i : Fin 3) : Set (Fin 3) := {response | response ≠ i}

def oneRecord : Fin 3 → Bool := fun _ => false

end APFControlCriterion
