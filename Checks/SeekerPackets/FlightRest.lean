import FlightTwelve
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

/-- Analysis only. The actual trial always uses spread, including the rest. -/
def rest (b : Bool) : JField := fun x y =>
  if x = site ∧ (y = site ∨ y = LinkedScale.away) then zeroJ else spread b x y

theorem sumBack (b : Bool) : spread b = addField (takeTwo b) (rest b) := by
  funext x y
  have ne : site ≠ LinkedScale.away := by decide
  by_cases e : x = site ∧ y = site
  · obtain ⟨rfl,rfl⟩ := e
    simp [addField,takeTwo,onlyAtJ,rest,ne,(bothCells b).1,TwoWays.jadd,nadd,zeroJ]
  by_cases f : x = site ∧ y = LinkedScale.away
  · obtain ⟨rfl,rfl⟩ := f
    simp [addField,takeTwo,onlyAtJ,rest,Ne.symm ne,(bothCells b).2.1,TwoWays.jadd,nadd,zeroJ]
  have g : ¬ (x = site ∧ (y = site ∨ y = LinkedScale.away)) := by tauto
  simp [addField,takeTwo,onlyAtJ,rest,g,e,f,TwoWays.jadd,nadd,zeroJ]

theorem readSum (L : LinksQ) (F G : JField) :
    selected L (addField F G) = TwoWays.jadd (selected L F) (selected L G) := by
  unfold selected
  rw [LinkedScale.flightAdd]
  simp [addField,gainPair,TwoWays.jadd,nadd]

theorem noExtra (L : LinksQ) (b : Bool) (e : selected L (spread b) = selected L (takeTwo b)) :
    selected L (rest b) = zeroJ := by
  rw [sumBack b,readSum] at e
  apply Prod.ext <;> apply Num4.ext <;>
    simp [TwoWays.jadd,nadd,Prod.ext_iff,Num4.ext_iff,zeroJ] at e ⊢ <;> omega

theorem tablePair (b : Bool) :
    selected (background b) (takeTwo b) =
      if b then FieldNetwork.opposed 0 0 (-4) 0 else zeroJ := by
  cases b <;> rfl

theorem paths (b : Bool) :
    selected (background b) (onlyAtJ site site (headJ b)) =
      (if b then FieldNetwork.opposed 0 0 (-2) 2 else FieldNetwork.opposed 0 0 2 (-2)) ∧
    selected (background b) (onlyAtJ site LinkedScale.away refJ) =
      (if b then FieldNetwork.opposed 0 0 (-2) (-2) else FieldNetwork.opposed 0 0 (-2) 2) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem witness (b : Bool) :
    selected (background b) (spread b) = (if b then FieldNetwork.opposed 0 0 (-4) 0 else zeroJ) := by
  cases b
  · exact twelveOff
  · exact twelveOn

theorem cancels (b : Bool) : selected (background b) (rest b) = zeroJ :=
  noExtra _ b ((witness b).trans (tablePair b).symm)

end Seeker.CommonFlight
