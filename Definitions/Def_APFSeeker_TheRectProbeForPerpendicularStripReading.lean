/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_TheRectProbeForPerpendicularStripReading
title: Rect probe in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, RectProbe148.lean and its original source and build records.
statement: The first tick after an eight-tick flight is the X tick.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.RectProbe148

open APFOne APFOne.Quarter APFOne.AWaysCarrying APFSib.Links

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Interference142 (zN)

open Seeker.Patterns139 (links primitive)

def pickup : V3 := ⟨2,1,-3⟩

def detector : V3 := ⟨2,-1,-2⟩

/-- The first tick after an eight-tick flight is the X tick. -/
def leg (L : LinksQ) (f : JField) : JField :=
  let tick := fun k => tickFirstThrough k (L k)
  tick 1 (tick 0 (tick 2 (tick 1 (tick 0 (madeFirstF pickup false f)))))

def five (A : ℤ → ℤ → ZMod 4) (u v : ℤ) : Num4 :=
  runW (links A) [.tick 0,.tick 1,.tick 2,.tick 0,.tick 1]
    (onlyAt pickup ⟨0,0,u,v⟩) detector

def plus (q : Num4) : Num4 := trueFrom (relay q) zN

def minus (q : Num4) : Num4 := trueFrom zN (relay q)

def mixed (a b : ZMod 4) (u v : ℤ) : Num4 :=
  let q : Num4 := ⟨0,0,u,v⟩
  minus (trueFrom
    (iPow a (relay (plus (minus (minus q)))))
    (iPow b (relay (plus (minus (plus q))))))

end Seeker.RectProbe148
