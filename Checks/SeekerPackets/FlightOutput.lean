import FlightService
import FlightCross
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

/-- One unit in the tally convention, used to match the previous numbers exactly. -/
def seedGain : Amp := (-1,-1)
def actual (b : Bool) (m : Memory) := arrive seedGain b m
def ideal (b : Bool) (m : Memory) :=
  prepared (initRoom m) (if b then -1 else 1) 1 1 1

theorem seedSize (N : ℤ) :
    (fits (field seedGain unitField site inlet) N ↔ 1 ≤ N) ∧
    ¬ fits (unitField site inlet) N := by
  change (fits (dotJ (-1) (-1)) N ↔ _) ∧ ¬ fits (dotJ 1 0) N
  simp [leastRoom,Cost.parity,dotJ,space,weightRow,Cost.norm]

theorem coordinates (b : Bool) (m : Memory) :
    (actual b m).1.2 site site = FieldNetwork.opposed 0 0 (if b then -1 else 1) 1 ∧
    (actual b m).1.2 site LinkedScale.away = FieldNetwork.opposed 0 0 2 2 ∧
    (actual b m).1.2 site inlet = dotJ (-4) 4 := by
  unfold actual
  rw [scaledCut]
  unfold field
  rw [(bothCells b).1,(bothCells b).2.1,(bothCells b).2.2]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem exactPacket (b : Bool) (m : Memory) :
    (actual b m).1.2 = addField (ideal b m).1.2 (field seedGain (rest b)) ∧
    selected (background b) (field seedGain (rest b)) = zeroJ := by
  have s : (ideal b m).1.2 = field seedGain (takeTwo b) := by
    change addField (LinkedScale.axis true (if b then -1 else 1) 1) (remote 1 1) = _
    funext x y
    by_cases e : x = site ∧ y = site <;> by_cases d : x = site ∧ y = LinkedScale.away <;>
      cases b <;> simp [LinkedScale.axis,FieldNetwork.launch,remote,field,beacon,takeTwo,addField,
        onlyAtJ,e,d,show site ≠ LinkedScale.away by decide,show LinkedScale.away ≠ site by decide,seedGain,headJ,refJ,zeroJ,TwoWays.jadd,nadd,joint,num,cmul,
        FieldNetwork.opposed]
  constructor
  · unfold actual
    rw [scaledCut,s,sumBack b,LinkedScale.together]
  · rw [scaledRead,cancels]
    rfl

theorem fixedReceiver (b : Bool) (m : Memory) :
    Downstream.signal (actual b m) = Downstream.signal (ideal b m) ∧
    Downstream.signal (actual b m) = gain seedGain b := by
  have e : Downstream.signal (actual b m) = gain seedGain b := by
    change selected relayLink (arrive seedGain b m).1.2 = _
    rw [scaledCut,scaledRead]
    cases b
    · exact congrArg (joint seedGain) sameReaderDark
    · exact congrArg (joint seedGain) twelveOn
  refine ⟨e.trans ?_,e⟩
  unfold ideal
  rw [LinkedScale.response]
  cases b <;> rfl


set_option maxHeartbeats 1400000
def assembled (book : TiedGrid.Rc → Bool) (m : Memory) (j : TwoWays.Joint2) :=
  put relayLink (ServingMotion.finish
    ((Function.update book (pairKey site) true,onlyAtJ site site j),m))

theorem asBuilt (s : Room) :
    put relayLink (nextRoom s) = assembled s.1.1 s.2 (Downstream.signal s) := rfl

theorem samePost (s t : Room) (e : Downstream.signal s = Downstream.signal t)
    (a : s.1.1 = t.1.1) (b : s.2 = t.2) :
    put relayLink (nextRoom s) = put relayLink (nextRoom t) := by
  rw [asBuilt s,asBuilt t,a,b,e]

theorem identicalFinish (m : Memory) :
    put relayLink (nextRoom (actual true m)) = put relayLink (nextRoom (ideal true m)) :=
  samePost _ _ (fixedReceiver true m).1 rfl rfl

theorem nativeTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    let s := launchOne seedGain m
    let t := actual true m
    let c := cutQ relayLink t
    let z := put relayLink (nextRoom (ideal true m))
    Executes stepQO motion (put relayLink s) (put relayLink t) ∧
    Executes stepQO Coupling.trial (put relayLink t) z ∧
    Executes stepQO (motion.append Coupling.trial) (put relayLink s) z ∧
    InClassQO C gTwo (put relayLink s) laterWord.val ∧
    WriterBoundary.ServesAt C hr c (act (writer site) c) ∧ met C hr hq z ∧
    resource gTwo laterWord.val = keys ∧ bill laterWord = 3 ∧
    cheapest C hr hq laterWord ∧
    (nextRoom t).1.2 = onlyAtJ site site (FieldNetwork.opposed 0 0 4 4) := by
  intro s t c z
  obtain ⟨a,b,_,d,e,f,g,_,_,_,_,j⟩ := serve C hc hr hq seedGain (by decide) m
  have eq : put relayLink (nextRoom (arrive seedGain true m)) = z := identicalFinish m
  refine ⟨a,?_,?_,f,d,?_,laterKeys,atKeys laterKeys,(bothMinimum C hc hr hq).2,j⟩
  · exact (congrArg (Executes stepQO Coupling.trial (put relayLink t)) eq).mp b
  · exact (congrArg (Executes stepQO (motion.append Coupling.trial) (put relayLink s)) eq).mp e
  · exact (congrArg (met C hr hq) eq).mp g

end Seeker.CommonFlight
