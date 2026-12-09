/-
Seeker 075 after Sib 262–264. W-04, original second-way list 120120.
An incoming contribution is a term of the installed tick, with no added read.
-/
import Definitions.Def_APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome APFOne.OpposedHome
namespace APFOne.IncomingSix

def east : V3 := ⟨1,0,0⟩
def west : V3 := ⟨-1,0,0⟩
def before (j : Joint2) := along false (cycleFrom 0 5) (onlyAtJ home home j)
def lastStep (F : JField) := tickSecondThrough 0 (tubeLinks 0) F
def paidPart (F : JField) := gainPair false (lastStep F home home)
def fromCell (p : V3) (F : JField) := paidPart (onlyAtJ home p (F home p))
def upper (j : Joint2) := held j.1.y j.1.z 0 0
def lower (j : Joint2) := held 0 0 j.2.r j.2.x
/-- Complex multiplication by 1-i on the opposed upper slot. -/
def compareGain (j : Joint2) := held (j.1.y+j.1.z) (j.1.z-j.1.y) 0 0
end APFOne.IncomingSix
