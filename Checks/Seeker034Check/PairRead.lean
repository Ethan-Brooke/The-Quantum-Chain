import ReachPrice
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
namespace Seeker.PairedRead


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

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

def roomOf (j : TwoWays.Joint2) (m : Memory) : Room :=
  ((fun _ => false, onlyAtJ site site j),m)

def lin (u : Num4) : Num4 :=
  ⟨-2*(u.r+u.y)+2*(u.x+u.z),-2*(u.r+u.y)-2*(u.x+u.z),4*u.r,4*u.x⟩

theorem rowLaw (u : Num4) :
    pass (pass (MarkGrid.onlyAt site u)) site = lin u := by
  rw [expandAt,passMix,passMix]
  unfold mix
  rw [sampleBasis.2.2.2.2.1,sampleBasis.2.2.2.2.2.1]
  apply Num4.ext <;> simp [lin,opOn,cmul,nadd] <;> ring

def kept (j : TwoWays.Joint2) :=
  FieldNetwork.opposed (4*j.1.r) (4*j.1.x) (lin j.2).r (lin j.2).x

theorem observe (j : TwoWays.Joint2) (m : Memory) :
    Downstream.signal (roomOf j m) = kept j := by
  change gainPair false (twiceQ relayLink (onlyAtJ site site j) site site) = _
  rw [(eachRow _ site).2,rowLaw,rowLaw]
  rfl

theorem observeAgain (j : TwoWays.Joint2) (m : Memory) :
    Downstream.signal (nextRoom (roomOf j m)) =
      FieldNetwork.opposed 0 0 (-8*(j.2.x+j.2.z)) (8*(j.2.r+j.2.y)) := by
  unfold Downstream.signal
  rw [(afterWriter _).1,observe,(eachRow _ site).2,rowLaw,rowLaw]
  apply Prod.ext <;> apply Num4.ext <;> simp [gainPair,lin,kept,FieldNetwork.opposed] <;> ring

end Seeker.PairedRead
