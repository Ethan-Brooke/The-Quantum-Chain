/-
Seeker, W-04 integration candidate, 8 December 2026. After Sib 262.
Source: Builder rows 492, 497, 498. The listed word is a one-way operation.
No change to the fragments admitted by the two-way receiver.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm
import Definitions.Def_APFSib_TheSumOfAPlacesCoordinatesARunOfTicksAlongListedAxesThroughLinksAndTheFarPlaceOneStepAheadAlongEachListedAxis

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.AWaysCarrying
open APFOne.TheHandOfAPlace APFSib.EveryTickWordSpreads
namespace APFOne.SixTicksHome

def home : V3 := ⟨0,0,0⟩
def axes : List (Fin 3) := [0,0,1,0,0,1]
def readHome (v : Num4) : Num4 := runTicks tubeLinks axes (onlyAt home v) home
def cycleFrom (k : Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | n+1 => cycleFrom k n ++ [k + (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) + 1]

end APFOne.SixTicksHome
