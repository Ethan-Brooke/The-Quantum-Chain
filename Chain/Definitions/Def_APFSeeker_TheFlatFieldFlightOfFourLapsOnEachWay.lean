/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_TheFlatFieldFlightOfFourLapsOnEachWay
title: Two simultaneous field readings after four original laps on each way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Seeker 128 and 130, MarkGrid.tickField, TwoWaysGrid.tickFirst/tickSecond, and Paper 24 Supplement v1.5, interaction matrix element.
statement: Defines the actual flat field evolution, two addressed coordinates, the general off-diagonal input, and its two native home impulses.
-/
import Definitions.Def_APFSeeker_TheFlatNativeImpulseColumnsAndTheThreeFlightSites
import Definitions.Def_APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site)
namespace Seeker.Field134

def oneLap (side : Bool) (F : JField) : JField :=
  if side then tickFirst 0 (tickFirst 2 (tickFirst 1 F))
  else tickSecond 0 (tickSecond 2 (tickSecond 1 F))

def laps (side : Bool) : Nat → JField → JField
  | 0, F => F
  | n+1, F => oneLap side (laps side n F)

def out (F : JField) : JField := laps false 4 (laps true 4 F)

def port (F : JField) : ℤ × ℤ := ((F firstSite secondSite).2.r,(F firstSite secondSite).2.x)
def portI (F : JField) : ℤ × ℤ := ((F thirdSite firstSite).1.y,(F thirdSite firstSite).1.z)

def input (a b c d : ℤ) : JField :=
  onlyAtJ site site (⟨0,0,a,b⟩,⟨c,d,0,0⟩)

def plus (F G : JField) : JField := fun p q => TwoWays.jadd (F p q) (G p q)

def scale (a b : ℤ) (u : V3 → Num4) : V3 → Num4 := fun p => TwoWays.cmul a b (u p)

def many : ℕ → (V3 → Num4) → V3 → Num4
  | 0, u => u
  | n+1,u => FieldLap130.singleLap (many n u)

end Seeker.Field134
