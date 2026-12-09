/-
Seeker · W-04 tree port of the opposed slots · 8 December 2026.
The home projection is evaluated. No physical writing or choice of axis is inferred.
-/
import Definitions.Def_APFOne_SixTicksHomeOnTheTubeAndTheCyclicClock
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome
namespace APFOne.OpposedHome

def held (r x y z : ℤ) : Joint2 := (⟨0,0,r,x⟩,⟨y,z,0,0⟩)
def along (first : Bool) : List (Fin 3) → JField → JField
  | [], F => F
  | k :: l, F => along first l (if first then tickFirstThrough k (tubeLinks k) F
      else tickSecondThrough k (tubeLinks k) F)
def opposedAtHome (first : Bool) (J : Joint2) : Joint2 :=
  gainPair false (along first axes (onlyAtJ home home J) home home)
end APFOne.OpposedHome
