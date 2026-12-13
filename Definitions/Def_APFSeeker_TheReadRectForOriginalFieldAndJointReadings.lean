/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheReadRectForOriginalFieldAndJointReadings
title: Read rect in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, ReadRect141.lean and its original source and build records.
statement: Defines read rect data for original field and joint readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_rect_run_statements_for_original_field_and_joint_readings
import Theorems.Thm_APFSeeker_the_rect_statements_for_original_field_and_joint_readings

set_option autoImplicit false

namespace Seeker.ReadRect141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.Quarter

open APFOccupant.LocalHalfTurn APFOne.TilingUnderH Seeker.Rect616 Seeker.RectRun141

def yRect (L : LinksQ) (p : V3) (viaX : Bool) : Num4 :=
  runW L (if viaX then [.tick 0,.tick 1,.tick 1] else [.tick 1,.tick 1,.tick 0])
    (onlyAt p unitN) (off p 1 2)

def xRect (L : LinksQ) (p : V3) (viaX : Bool) : Num4 :=
  runW L (if viaX then [.tick 0,.tick 0,.tick 1] else [.tick 1,.tick 0,.tick 0])
    (onlyAt p unitN) (off p 2 1)

end Seeker.ReadRect141
