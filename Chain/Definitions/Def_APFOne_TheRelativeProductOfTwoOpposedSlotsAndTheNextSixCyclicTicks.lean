/-
Seeker · W-04 tree ports of the retained pair in 070 and the mark in 071.
The opposed projection specifies a value only. No free recorder is added.
-/
import Definitions.Def_APFOne_OpposedSlotsOfAJointAndListedTicksOnEitherWay
import Definitions.Def_APFOne_WhatCanBeFoundInTurnFromAJoint

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFOne.SixTicksHome APFPaper1.RecordOccupant APFOne.ByTheTie
namespace APFOne.OpposedHome

def relative (j : Joint2) : ℤ × ℤ :=
  (j.1.y*j.2.r+j.1.z*j.2.x, j.1.z*j.2.r-j.1.y*j.2.x)
def openWay (j : Joint2) (i : Fin 2) := NoSide sideOfWay (foundInTurn j) theTie i
def leftSide : Two := fun i => decide (i = 0)
def rightSide : Two := fun i => decide (i = 1)
def atSix (q : Num4) : Num4 :=
  APFSib.EveryTickWordSpreads.runTicks APFOne.TheHandOfAPlace.tubeLinks (cycleFrom 0 6)
    (APFPaper6.MarkGrid.onlyAt home q) home
def again (j : Joint2) :=
  gainPair false (along false (cycleFrom 0 6) (onlyAtJ home home j) home home)
end APFOne.OpposedHome
