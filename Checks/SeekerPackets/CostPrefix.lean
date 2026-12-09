import CostCandidates
import Definitions.Def_APFB07a_ProtocolBinding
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
namespace Seeker.Cost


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
set_option maxHeartbeats 900000

def beforePair (late : Bool) (m : Memory) := enter late (start site true m)
def middle (late : Bool) (m : Memory) := act (writer site) (cutQ relayLink (beforePair late m))
def terminal (late : Bool) (m : Memory) := leave (!late) (middle late m)

theorem beforeRun (late : Bool) (m : Memory) :
    Executes stepQO (flyFor late) (loadAt flat relayLink true m)
      (put relayLink (cutQ relayLink (beforePair late m))) := by
  cases late
  · exact motionRun relayLink (start site true m)
  · exact (executes_append stepQO motion motion _ _).mpr
      ⟨_,motionRun relayLink (start site true m),motionRun relayLink (freshCut true m)⟩

theorem midRun (late : Bool) (m : Memory) :
    Executes stepQO pairRead (put relayLink (cutQ relayLink (beforePair late m)))
      (put relayLink (middle late m)) := by
  have ok : Downstream.signal (beforePair late m) ≠ zeroJ := by
    cases late
    · exact firstLive true m
    · exact freshLive true m
  exact ⟨_,⟨ok,rfl⟩,_,⟨(afterWriter (beforePair late m)).2,rfl⟩,rfl⟩

theorem liveMiddle (late : Bool) (m : Memory) : mode (middle late m) late := by
  obtain ⟨a,b,c,d,shape,nz,flag⟩ := initialMode late m
  have same : (middle late m).1.2 = (firstEnd late m).1.2 := by cases late <;> rfl
  exact ⟨a,b,c,d,same.trans shape,nz,flag⟩

end Seeker.Cost
