/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_the_single_source_statements_for_held_modulator_states
title: Single source in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, SingleSource149.lean and its original source and build records.
statement: For the same candidate renaming, the second clause identifies its action on the specified held states. The pulse test determines the whole wiring clause.
-/
import Definitions.Def_APFSeeker_TheSingleSourceForHeldModulatorStates

set_option autoImplicit false

namespace Seeker.SingleSource149

/-- For exactly two entries, the support even determines repeated inputs. -/
theorem sameEntriesIff {α : Type} (a b c d : α) :
    SameEntries a b c d ↔ ∀ x : α, (x = a ∨ x = b) ↔ (x = c ∨ x = d) := by
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) x <;> simp [or_comm]
  · intro same
    have A := (same a).mp (Or.inl rfl)
    have B := (same b).mp (Or.inr rfl)
    have C := (same c).mpr (Or.inl rfl)
    have D := (same d).mpr (Or.inr rfl)
    rcases A with ac | ad
    · rcases B with bc | bd
      · have db : d = b := D.elim (fun da => da.trans (ac.trans bc.symm)) id
        exact Or.inl ⟨ac,db.symm⟩
      · exact Or.inl ⟨ac,bd⟩
    · rcases B with bc | bd
      · exact Or.inr ⟨ad,bc⟩
      · have cb : c = b := C.elim (fun ca => ca.trans (ad.trans bd.symm)) id
        exact Or.inr ⟨ad,cb.symm⟩

private theorem pulseOff {n : Nat} (x a b : Source n) :
    LawsOfForm.nor2 (pulse x a) (pulse x b) = false ↔ x = a ∨ x = b := by
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [pulse,LawsOfForm.nor2,eq_comm]

/-- One high source and one native NOR update recover the support of each gate.
The lifted renaming always leaves the external source fixed. -/
theorem singleSourcesIffWiring {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n)) :
    OnSingleSources w r ↔ PreservesWiring w r := by
  constructor
  · intro checks i
    apply (sameEntriesIff ..).mpr
    intro j
    rw [← pulseOff j,← pulseOff j]
    exact (checks i j).congr_left
  · intro wiring i j
    change LawsOfForm.nor2 (pulse j (lift r (w i).1)) (pulse j (lift r (w i).2)) =
      LawsOfForm.nor2 (pulse j (w (r i)).1) (pulse j (w (r i)).2)
    rcases wiring i with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b]; simp [LawsOfForm.nor2,Bool.or_comm]

theorem wiringIffAllStates {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n)) :
    PreservesWiring w r ↔ OnAllStates w r := by
  constructor
  · intro wiring s i
    change LawsOfForm.nor2 (s (lift r (w i).1)) (s (lift r (w i).2)) =
      LawsOfForm.nor2 (s (w (r i)).1) (s (w (r i)).2)
    rcases wiring i with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b]; simp [LawsOfForm.nor2,Bool.or_comm]
  · intro allStates
    apply (singleSourcesIffWiring w r).mp
    intro i j
    exact allStates (pulse j) i

/-- For the same candidate renaming, the second clause identifies its action on
the specified held states. The pulse test determines the whole wiring clause. -/
theorem halfTurnCriterion {n : Nat} (w : Wiring n) (r : Equiv.Perm (Fin n))
    (held : Fin 4 → Fin n → Bool) :
    (OnSingleSources w r ∧ ∀ p : Fin 4, held (p + 2) = held p ∘ r) ↔
    (PreservesWiring w r ∧ ∀ p : Fin 4, held (p + 2) = held p ∘ r) :=
  and_congr_left (fun _ => singleSourcesIffWiring w r)

end Seeker.SingleSource149
