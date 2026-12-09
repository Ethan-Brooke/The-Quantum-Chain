import ScaleTest
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.CommonFlight


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 35000000
set_option maxRecDepth 64000

/-- One address pair, one bottom-right component. The first way stays at the receiver. -/
def inlet : V3 := ⟨-2,-2,2⟩
def dotJ (a b : ℤ) : TwoWays.Joint2 := (⟨0,0,0,0⟩,⟨0,0,a,b⟩)
def unitField := onlyAtJ site inlet (dotJ 1 0)
def initRoom (m : Memory) : Room := ((fun _ => false,unitField),m)
def edge : V3 := ⟨-1,0,0⟩
/-- True is the unchanged background. False changes one static link throughout. -/
def background (b : Bool) : LinksQ :=
  if b then relayLink else fun k p => if k = 0 ∧ p = edge then 3 else relayLink k p

def spread (b : Bool) := twiceQ (background b) unitField
def stage (b : Bool) (m : Memory) := cutQ (background b) (initRoom m)
def headJ (b : Bool) := if b then FieldNetwork.opposed 0 0 0 (-1)
  else FieldNetwork.opposed 0 0 (-1) 0
def refJ := FieldNetwork.opposed 0 0 (-2) 0
def takeTwo (b : Bool) := addField (onlyAtJ site site (headJ b)) (onlyAtJ site LinkedScale.away refJ)
def selected (L : LinksQ) (F : JField) := gainPair false (twiceQ L F site site)

theorem oneOrigin :
    unitField = pairF (MarkGrid.onlyAt site ⟨0,0,1,0⟩) (MarkGrid.onlyAt inlet ⟨0,0,1,0⟩) ∧
    layer 0 unitField := by
  constructor
  · funext x y
    by_cases a : x = site <;> by_cases b : y = inlet <;>
      simp [unitField,onlyAtJ,pairF,MarkGrid.onlyAt,a,b,dotJ,TwoWays.pairOf,cmul,zeroJ]
  · intro x y hy
    have ne : y ≠ inlet := by
      rintro rfl
      exact hy (by simp [band,inlet])
    simp [unitField,onlyAtJ,ne]

theorem bothCells (b : Bool) :
    spread b site site = headJ b ∧ spread b site LinkedScale.away = refJ ∧
    spread b site inlet = dotJ 0 (-4) := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem otherCells (b : Bool) : spread b ≠ takeTwo b := by
  intro h
  have e := (bothCells b).2.2
  rw [h] at e
  cases b <;> exact (by decide : ¬ _ ) e


end Seeker.CommonFlight
