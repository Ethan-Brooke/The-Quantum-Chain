/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_PlanarWorldWordsAndTheirTransverseControl
title: The complete planar world-word grammar agrees in the plane on a reflected pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in WorldArrow139; Builder pass 608, section 3.
statement: The complete planar world-word grammar agrees in the plane on a reflected pair. A common transverse test distinguishes them.
-/
import Definitions.Def_APFSeeker_PlanarWordsAndReflectedCalibrationFields
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm

set_option autoImplicit false

namespace Seeker.WorldArrow139

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.Mirror APFOne.AWaysCarrying APFOne.TheHandOfAPlace Seeker.Arrow139

/-- All four row-492 constructors, with spatial operations restricted to the plane. -/
def inPlane : WorldStep → Prop
  | .tick k => k = 0 ∨ k = 1
  | .make q _ | .knockAt q => q.z = 0
  | .knock => True

def home : V3 := ⟨0,0,0⟩

def incoming : V3 → Num4 := onlyAt ⟨0,0,-1⟩ ⟨1,0,0,-1⟩

end Seeker.WorldArrow139
