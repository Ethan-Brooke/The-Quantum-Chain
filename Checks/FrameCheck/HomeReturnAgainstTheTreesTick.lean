/-
A check file, beside the tree (Sib, 8 December 2026). Imports two of the tree's Def files only,
to show that HomeReturnNoImports.lean runs the tree's own tick: the same six ticks, through
`APFSib.Links.tickThrough` and row 497's `tubeLinks`, give the same home block.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace SibFrameCheck.Tree

def at0 (q : Num4) : V3 → Num4 := fun p =>
  if p.x = 0 ∧ p.y = 0 ∧ p.z = 0 then q else ⟨0, 0, 0, 0⟩

def T (k : Fin 3) (ψ : V3 → Num4) : V3 → Num4 :=
  tickThrough k (APFOne.TheHandOfAPlace.tubeLinks k) ψ

/-- The word 0 0 1 0 0 1, first tick first. -/
def six (ψ : V3 → Num4) : V3 → Num4 := T 1 (T 0 (T 0 (T 1 (T 0 (T 0 ψ)))))

def origin : V3 := ⟨0, 0, 0⟩

/-- With the axis, one: home as a = -2i and b = -2i, that is (r, x, y, z) = (0, -2, 0, -2). -/
theorem the_with_axis_part_comes_home_on_one_direction :
    six (at0 ⟨1, 0, 0, 0⟩) origin = ⟨0, -2, 0, -2⟩ := by decide

/-- The with-axis part's second unit, i: home as i times the same, (2, 0, 2, 0). -/
theorem its_quarter_turn_comes_home_on_the_same_direction :
    six (at0 ⟨0, 1, 0, 0⟩) origin = ⟨2, 0, 2, 0⟩ := by decide

/-- Against the axis, one and i: nothing comes home. -/
theorem the_against_part_comes_home_as_nothing :
    six (at0 ⟨0, 0, 1, 0⟩) origin = ⟨0, 0, 0, 0⟩ ∧ six (at0 ⟨0, 0, 0, 1⟩) origin = ⟨0, 0, 0, 0⟩ := by
  decide

end SibFrameCheck.Tree
