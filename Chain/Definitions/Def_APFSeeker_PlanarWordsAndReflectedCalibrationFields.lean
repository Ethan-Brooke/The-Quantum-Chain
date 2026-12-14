/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_PlanarWordsAndReflectedCalibrationFields
title: Reflection commutes with the specified planar operations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Arrow139; Builder pass 608, section 3.
statement: Reflection commutes with the specified planar operations. A named transverse tick separates the calibrated fields.
-/
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces

set_option autoImplicit false

namespace Seeker.Arrow139

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.Mirror APFOne.TubeForm APFOne.Quarter

def throughPlane (p : V3) : V3 := ⟨p.x, p.y, -p.z⟩

def seenOtherSide (f : V3 → Num4) (p : V3) : Num4 := f (throughPlane p)

/-- A planar operation can knock the field, tick in the plane, or make at a plane site. -/
def planar : OneStep → Prop
  | .knock => True
  | .tick k => k = 0 ∨ k = 1
  | .make q _ => q.z = 0

def origin : V3 := ⟨0,0,0⟩

def up : V3 := ⟨0,0,1⟩

def down : V3 := ⟨0,0,-1⟩

def toward : V3 → Num4 := onlyAt origin ⟨1,0,0,-1⟩

def away : V3 → Num4 := onlyAt origin ⟨1,0,0,1⟩

def offPlane : V3 → Num4 := onlyAt down ⟨1,0,0,-1⟩

end Seeker.Arrow139
