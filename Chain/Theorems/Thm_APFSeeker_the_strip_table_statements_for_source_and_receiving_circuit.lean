/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_strip_table_statements_for_source_and_receiving_circuit
title: Strip table in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, StripTable152.lean and its original source and build records.
statement: Even supplying the identical switched input does not allow the two-port observer to test whole-ring heldness at every reached cut.
-/
import Definitions.Def_APFSeeker_TheStripTableForSourceAndReceivingCircuit

set_option autoImplicit false

open APFMark.Inside (signZ)

open APFOccupant.StripRecord (settle)

open APFPaper5.K1.SideAndRing (held)

open Seeker.Interface149 (Phase input eight)

open Seeker.Trace150 (expected)

open Seeker.Identify150 (switched)

namespace Seeker.StripTable152

/-- The two existing signed rounds agree with the neighboring held endpoints. -/
theorem settledDictionary : ∀ p : Phase,
    settle true (ports (eight p)) = ports (eight (p+1)) ∧
    settle false (ports (eight (p+1))) = ports (eight p) := by decide +kernel

theorem distinct : ∀ x y : Cut, observed x = observed y → x = y := by decide +kernel

/-- Any fixed dictionary recovering every gate answer must distinguish all sixteen cuts. -/
theorem stateLowerBound {α : Type*} [Fintype α] (encode : Cut → α) (read : α → Gates)
    (ok : ∀ q, read (encode q) = observed q) : 16 ≤ Fintype.card α := by
  have hinj : Function.Injective encode := fun x y eq =>
    distinct x y ((ok x).symm.trans ((congrArg read eq).trans (ok y)))
  simpa [Cut, Interface149.Phase] using Fintype.card_le_of_injective encode hinj

theorem stepOrbit (s : Bool) (p : Phase) (x : ℤ × ℤ) :
    settle s (orbit x p) = orbit x (advance s p) := by
  rcases x with ⟨a,b⟩
  fin_cases p <;> cases s <;>
    simp [settle, orbit, advance, APFOccupant.StripForm.round, APFOccupant.StripForm.roundBack,
      APFOccupant.StripForm.crossOne, APFOccupant.StripForm.reenter]

theorem wordOrbit (x : ℤ × ℤ) (w : List Bool) (p : Phase) :
    walk w (orbit x p) = orbit x (w.foldl (fun j s => advance s j) p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s rest ih => simpa only [walk,stepOrbit,List.foldl_cons] using ih (advance s p)

/-- An arbitrary cut-dependent list of forward/back rounds from one common
seed still cannot encode the sixteen observations in the resulting pair. -/
theorem noSettleWords (x : ℤ × ℤ) : ¬ ∃ (send : Cut → List Bool) (read : (ℤ × ℤ) → Gates),
    ∀ q, read (walk (send q) x) = observed q := by
  rintro ⟨send,read,ok⟩
  let encode := fun q => (send q).foldl (fun j s => advance s j) (0 : Phase)
  have h (q : Cut) : (read ∘ orbit x) (encode q) = observed q := by
    change read (orbit x _) = observed q
    rw [← wordOrbit x (send q) 0]
    exact ok q
  have bound := stateLowerBound encode (read ∘ orbit x) h
  revert bound
  decide

theorem largestSpecs : (∀ a b, largest a = largest b → a = b) ∧
    (∀ a, ports (observed (largest a)) = (-1,1)) := by decide +kernel

theorem extraLowerBound {α : Type*} [Fintype α] (extra : Cut → α)
    (read : (ℤ × ℤ) → α → Gates)
    (ok : ∀ q, read (ports (observed q)) (extra q) = observed q) : 5 ≤ Fintype.card α := by
  have eq (i : Fin 5) : read (-1,1) (extra (largest i)) = observed (largest i) := by
    simpa only [largestSpecs.2 i] using ok (largest i)
  have inj : Function.Injective (extra ∘ largest) := by
    intro i j h
    exact largestSpecs.1 i j (distinct _ _ ((eq i).symm.trans ((congrArg (read (-1,1)) h).trans (eq j))))
  simpa using Fintype.card_le_of_injective (extra ∘ largest) inj

theorem recoverWithFive : ∃ read : ((ℤ × ℤ) × Fin 5) → Gates, ∀ q, read (code q) = observed q := by
  classical
  have inj : ∀ a b, code a = code b → a = b := by decide +kernel
  exact ⟨observed ∘ Function.invFun code, fun q => congrArg observed (Function.leftInverse_invFun inj q)⟩

/-- Even supplying the identical switched input does not allow the two-port observer
to test whole-ring heldness at every reached cut. -/
theorem heldCollision :
    ports (observed (1,2)) = ports (observed (1,3)) ∧
    ¬ held (switched 1,observed (1,2)) ∧ held (switched 1,observed (1,3)) := by
  unfold held
  decide +kernel

theorem noHeldDecoder : ¬ ∃ ask : Bool → (ℤ × ℤ) → Prop,
    ∀ q : Cut, ask (switched q.1) (ports (observed q)) ↔ held (switched q.1,observed q) := by
  rintro ⟨ask,h⟩
  exact heldCollision.2.1 ((h (1,2)).1 (heldCollision.1 ▸ ((h (1,3)).2 heldCollision.2.2)))

theorem gateCollision : ports (observed (0,0)) = ports (observed (0,1)) ∧
    observed (0,0) 1 = false ∧ observed (0,1) 1 = true := by decide +kernel

end Seeker.StripTable152
