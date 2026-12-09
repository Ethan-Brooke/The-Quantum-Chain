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

def launchOne (n : Amp) (m : Memory) := shiftGrid (initRoom m) (field n unitField)
def arrive (n : Amp) (b : Bool) (m : Memory) := cutQ (background b) (launchOne n m)
def gain (n : Amp) (b : Bool) := joint n (if b then FieldNetwork.opposed 0 0 (-4) 0 else zeroJ)

theorem scaledCut (n : Amp) (b : Bool) (m : Memory) :
    (arrive n b m).1.2 = field n (spread b) :=
  LinkedScale.flightScale (background b) n unitField

theorem scaledRead (n : Amp) (L : LinksQ) (F : JField) :
    selected L (field n F) = joint n (selected L F) := by
  unfold selected
  rw [LinkedScale.flightScale]
  exact CornerScalar.project _ _ _

theorem realGain (n : Amp) (b : Bool) (m : Memory) :
    selected (background b) (arrive n b m).1.2 = gain n b := by
  rw [scaledCut,scaledRead]
  cases b
  · exact congrArg (joint n) twelveOff
  · exact congrArg (joint n) twelveOn

theorem bright (n : Amp) (m : Memory) (nz : n ≠ (0,0)) :
    Downstream.signal (cutQ relayLink (launchOne n m)) ≠ zeroJ := by
  change selected (background true) (arrive n true m).1.2 ≠ zeroJ
  rw [realGain]
  simp [gain,joint,num,cmul,FieldNetwork.opposed,zeroJ,Prod.ext_iff] at nz ⊢
  omega

theorem dark (n : Amp) (m : Memory) (C : NNReal) :
    let L := background false
    let x := put L (launchOne n m)
    let t := put L (arrive n false m)
    Executes stepQO motion x t ∧
    (¬ ∃ z, Executes stepQO Coupling.trial t z) ∧ ¬ InClassQO C gTwo x laterWord.val := by
  intro L x t
  have ng : ¬ ∃ z, Executes stepQO Coupling.trial t z := by
    rintro ⟨z,go⟩
    obtain ⟨u,pre,_,⟨guard,_⟩,_⟩ :=
      (executes_append stepQO motion (writeServe site) _ _).mp go
    have eq := uniqueQ _ pre (motionRun L (arrive n false m))
    subst u
    change selected (background false) (arrive n false m).1.2 ≠ zeroJ at guard
    rw [realGain] at guard
    exact guard (by simp [gain,joint,num,cmul,zeroJ])
  refine ⟨motionRun _ _,ng,?_⟩
  rintro ⟨⟨z,go⟩,_⟩
  obtain ⟨u,pre,tail⟩ := (executes_append stepQO motion Coupling.trial _ _).mp go
  have eq := uniqueQ _ pre (motionRun L (launchOne n m))
  subst u
  exact ng ⟨z,tail⟩

theorem serve (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (n : Amp) (nz : n ≠ (0,0)) (m : Memory) :
    let x := put relayLink (launchOne n m)
    let s := arrive n true m
    let t := put relayLink s
    let c := cutQ relayLink s
    let z := put relayLink (nextRoom s)
    Executes stepQO motion x t ∧ Executes stepQO Coupling.trial t z ∧
    InClassQO C gTwo t sameWord.val ∧
    WriterBoundary.ServesAt C hr c (act (writer site) c) ∧
    Executes stepQO (motion.append Coupling.trial) x z ∧
    InClassQO C gTwo x laterWord.val ∧ met C hr hq z ∧
    s.1.1 = (fun _ => false) ∧ c.1.1 = (fun _ => false) ∧ s.2 = m ∧
    (nextRoom s).1.1 (pairKey site) = true ∧
    (nextRoom s).1.2 = onlyAtJ site site (gain n true) := by
  intro x s t c z
  obtain ⟨a,b,d,e,f,g,h⟩ := beforeAndAfter C hc hr hq (launchOne n m) (bright n m nz)
  refine ⟨a,b,d,e,f,g,h,rfl,rfl,rfl,(afterWriter s).2,?_⟩
  exact (afterWriter s).1.trans (congrArg (onlyAtJ site site) (realGain n true m))

theorem entireBill (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) :
    charge motion = ∅ ∧
    laterWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    laterWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ S : Finset (SignRequirement.Task C hr),
      laterWord ∈ Retarget.joints C hr gTwo S ↔ sameWord ∈ Retarget.joints C hr gTwo S) ∧
    resource gTwo laterWord.val = keys ∧ resource gTwo sameWord.val = keys ∧
    cheapest C hr hq sameWord ∧ cheapest C hr hq laterWord ∧
    bill laterWord = 3 ∧ bill sameWord = 3 := by
  obtain ⟨a,b,d,_⟩ := sameRequirements C hr hq
  exact ⟨Coupling.cost.1,a,b,d,laterKeys,Coupling.cost.2.1,(bothMinimum C hc hr hq).1,
    (bothMinimum C hc hr hq).2,atKeys laterKeys,atKeys Coupling.cost.2.1⟩

end Seeker.CommonFlight
