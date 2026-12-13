/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheTranslateForSerialRectangleReadings
title: Translate in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Translate160.lean and its original source and build records.
statement: Translate the first way while leaving the spectator coordinate untouched.
-/
import Theorems.Thm_APFSeeker_the_rect_probe_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Translate160

open APFOne.Quarter APFSib.Links APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFPaper6.TwoWaysGrid Seeker.Patterns139

/-- Translate the first way while leaving the spectator coordinate untouched. -/
def place (dy dz : ℤ) (p : V3) : V3 := ⟨p.x,p.y+dy,p.z+dz⟩

def pull (dy dz : ℤ) (f : JField) : JField := fun p q => f (place dy dz p) q

def fiveAt (pickup : V3) (L : LinksQ) (f : JField) : JField :=
  let tick := fun k => tickFirstThrough k (L k)
  tick 1 (tick 0 (tick 2 (tick 1 (tick 0 (madeFirstF pickup false f)))))

end Seeker.Translate160
