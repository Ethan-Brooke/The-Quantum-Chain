import LocalSeedControl
import Definitions.Def_APFB06_JointByTheTie

set_option autoImplicit false
set_option maxRecDepth 20000

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site low high)
namespace APFOne.PositiveCell

/-- None keeps only the local singlet. Some b adds both incoming packets at sign b. -/
noncomputable def trial : Option Bool → St gTwo
  | none => LocalSeedControl.start
  | some b => JointTicks.start b

/-- Both native component masks are nonzero at the two prepared remote corners. -/
def bothContributions (f : JField) : Bool :=
  decide ((f low high).1 ≠ zeroJ.1 ∧ (f low high).2 ≠ zeroJ.2 ∧
          (f high low).1 ≠ zeroJ.1 ∧ (f high low).2 ≠ zeroJ.2)

noncomputable def incoming (u : Option Bool) : Bool :=
  bothContributions (trial u).1.2

theorem incoming_absent : incoming none = false := rfl

theorem incoming_at_either_sign (b : Bool) : incoming (some b) = true := by
  cases b <;> rfl

/-- Apply the existing held-reading definition to the cell of trials compatible
with a single observed outcome. Unit labels that outcome, not a new physical address. -/
def held {X : Type*} (cell : X → Prop) (reading : X → Bool) (side : Bool) : Prop :=
  APFB06.ByTheTie.ReadingHeld (fun (_ : Unit) x => cell x) {()} reading side

theorem held_iff {X : Type*} (cell : X → Prop) (q : X → Bool) (side : Bool) :
    held cell q side ↔ (∃ x, cell x) ∧ ∀ x, cell x → q x = side := by
  simp [held, APFB06.ByTheTie.ReadingHeld, APFPaper1.RecordOccupant.allowed,
    Set.Nonempty]

/-- A nonvacuous positive certificate of these incoming ways requires the
whole affirmative cell to omit the actual local-only preparation. No negative
record, or detection at both signs, occurs in this statement. -/
theorem positive_source_iff (cell : Option Bool → Prop) :
    held cell incoming true ↔ (∃ b, cell (some b)) ∧ ¬ cell none := by
  rw [held_iff]
  constructor
  · rintro ⟨⟨u,yes⟩,all⟩
    have no : ¬ cell none := fun h => Bool.noConfusion (incoming_absent.symm.trans (all none h))
    refine ⟨?_,no⟩
    cases u with
    | none => exact (no yes).elim
    | some b => exact ⟨b,yes⟩
  · rintro ⟨⟨b,yes⟩,no⟩
    refine ⟨⟨some b,yes⟩,?_⟩
    rintro (_|s) h
    · exact (no h).elim
    · exact incoming_at_either_sign s

/-- Different actual preparations yielding the same observed outcome rule out
either held side, even if neither produces a negative record. -/
theorem mixed_cell {cell : Option Bool → Prop} {sign : Bool}
    (present : cell (some sign)) (absent : cell none) (side : Bool) :
    ¬ held cell incoming side := by
  intro h
  have fixed := ((held_iff _ _ _).mp h).2
  have clash := (fixed _ absent).trans (fixed _ present).symm
  rw [incoming_absent,incoming_at_either_sign] at clash
  exact Bool.noConfusion clash

#print axioms incoming_absent
#print axioms incoming_at_either_sign
#print axioms held_iff
#print axioms positive_source_iff
#print axioms mixed_cell
end APFOne.PositiveCell
