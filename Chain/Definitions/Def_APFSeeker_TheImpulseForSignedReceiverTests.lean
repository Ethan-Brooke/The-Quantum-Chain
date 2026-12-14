/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheImpulseForSignedReceiverTests
title: Impulse in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Impulse161.lean and its original source and build records.
statement: Complex multiplication on both headings of the four integer components.
-/
import Theorems.Thm_APFSeeker_the_signed_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_route_field_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Impulse161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Receiver142 (column component)

/-- Complex multiplication on both headings of the four integer components. -/
def scale (u v : ℤ) (a : Num4) : Num4 :=
  ⟨u*a.r-v*a.x,v*a.r+u*a.x,u*a.y-v*a.z,v*a.y+u*a.z⟩

def runNum (L : LinksQ) : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [],f => f
  | k::ks,f => runNum L ks (tickThrough k (L k) f)

def runField (L : LinksQ) : List (Fin 3) → JField → JField
  | [],f => f
  | k::ks,f => runField L ks (tickFirstThrough k (L k) f)

def response (p : V3) (L : LinksQ) (ks : List (Fin 3)) := runNum L ks (onlyAt p ⟨0,0,1,0⟩)

end Seeker.Impulse161
