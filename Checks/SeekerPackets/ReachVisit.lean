import ReachClass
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
namespace Seeker.SourceReach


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

def visitJ : TwoWays.Joint2 := (⟨0,0,1,1⟩,⟨0,0,-1,-1⟩)
def upperMate : TwoWays.Joint2 := (⟨0,0,1,1⟩,nilRow)
def retainRow : Fr gTwo gTwo := .grid _ (.mk (0,0) true site false)
def retainPlace : Fr gTwo gTwo := .grid _ (.mk (0,0) false inlet false)
def rKey := TiedGrid.wayRec true (0,0) site false
def pKey := TiedGrid.wayRec false (0,0) inlet false
def rStage (m : Memory) := act retainRow (freshCut false m)
def pStage (m : Memory) := act retainPlace (rStage m)
def prefixR := motion.append (Word.single retainRow)
def prefixP := prefixR.append (Word.single retainPlace)

theorem visits (m : Memory) :
    (freshCut false m).1.2 site inlet = visitJ ∧
    (freshCut true m).1.2 site inlet = (⟨0,0,1,-1⟩,⟨0,0,1,-1⟩) ∧
    visitJ = TwoWays.jadd upperMate ((launchOne seedGain m).1.2 site inlet) := by
  exact ⟨rfl,rfl,rfl⟩

theorem intact (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) (m : Memory) :
    let x := loadAt flat relayLink false m
    let s := freshCut false m
    let c := cutQ relayLink s
    let z := put relayLink (nextRoom s)
    Executes stepQO motion x (put relayLink s) ∧
    s.1.2 site inlet = TwoWays.jadd upperMate ((launchOne seedGain m).1.2 site inlet) ∧
    Executes stepQO Coupling.trial (put relayLink s) z ∧
    Executes stepQO (motion.append Coupling.trial) x z ∧
    InClassQO C gTwo x laterWord.val ∧ WriterBoundary.ServesAt C hr c (act (writer site) c) ∧
    met C hr hq z ∧ bill laterWord = 3 ∧ cheapest C hr hq laterWord ∧
    (nextRoom s).1.2 = onlyAtJ site site (FieldNetwork.opposed (-24) 0 0 4) := by
  intro x s c z
  obtain ⟨a,b,_,d,e,f,g⟩ := beforeAndAfter C hc hr hq (start site false m) (freshLive false m)
  exact ⟨a,(visits m).1.trans (visits m).2.2,b,e,f,d,g,atKeys laterKeys,
    (bothMinimum C hc hr hq).2,lateField false m⟩

theorem rowResult (m : Memory) :
    (rStage m).1.2 site inlet = dotJ (-1) (-1) ∧
    (rStage m).1.2 site site = (nilRow,⟨4,4,-4,0⟩) := by
  constructor
  · change TwoWays.gainFirst false ((freshCut false m).1.2 site inlet) = _
    rw [(visits m).1]
    rfl
  · rfl

theorem isolated (m : Memory) :
    (pStage m).1.2 = (launchOne seedGain m).1.2 ∧
    (pStage m).1.1 rKey = true ∧ (pStage m).1.1 pKey = true ∧
    (pStage m).1.1 (pairKey site) = false := by
  have h : rKey ≠ pKey := by decide
  refine ⟨?_,?_,?_,?_⟩
  · change madeSecondF inlet false (rStage m).1.2 = field seedGain unitField
    funext x y
    by_cases a : x = site
    · subst x
      rw [madeSecondF,(rowResult m).1]
      by_cases b : y = inlet
      · subst y; rfl
      · simp [field,unitField,onlyAtJ,b,joint,num,cmul,zeroJ]
    · have zero : (rStage m).1.2 x inlet = zeroJ := by
        change madeFirstF site false (freshCut false m).1.2 x inlet = _
        simp [madeFirstF,a]
      simp [madeSecondF,zero,TwoWays.gainSecond,MarkWorld.partOn,field,unitField,onlyAtJ,
        a,zeroJ,joint,num,cmul]
  · change Function.update (Function.update (fun _ => false) rKey true) pKey true rKey = true
    rw [Function.update_of_ne h,Function.update_self]
  · change Function.update (Function.update (fun _ => false) rKey true) pKey true pKey = true
    rw [Function.update_self]
  · change Function.update (Function.update (fun _ => false) rKey true) pKey true (pairKey site) = false
    rw [Function.update_of_ne (by decide : pairKey site ≠ pKey),
      Function.update_of_ne (by decide : pairKey site ≠ rKey)]

end Seeker.SourceReach
