import ScaleCorners
import FieldContinuation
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
namespace Seeker.LinkedScale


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

/-- An algebraic change of preparation. This is not an extra primitive of Fr. -/
def combine (R : JField) (s : Room) : Room := shiftGrid s (addField s.1.2 R)
def refPacket (b : Bool) := axis b (-1) (-1)

theorem addAxis (b : Bool) (a d u v : ℤ) :
    addField (axis b a d) (axis b u v) = axis b (a+u) (d+v) := by
  funext p q
  by_cases pos : p = site ∧ q = site <;> cases b <;>
    simp [addField,axis,FieldNetwork.launch,FieldNetwork.opposed,onlyAtJ,pos,
      TwoWays.jadd,nadd,zeroJ]

theorem emptyMix (b : Bool) (s : Room) :
    (combine (refPacket b) (small b s)).1.2 = FieldNetwork.launch 0 0 0 0 := by
  change addField (axis b 1 1) (axis b (-1) (-1)) = _
  rw [addAxis]
  cases b <;> rfl

theorem actualMix (b : Bool) (m : Memory) :
    mode (combine (refPacket b) (finalRoom b m)) b := by
  cases b
  · refine ⟨71,23,0,0,?_,by decide,by decide⟩
    change addField (finalRoom false m).1.2 (refPacket false) = _
    rw [(pairValue m).1]
    exact addAxis false 72 24 (-1) (-1)
  · refine ⟨0,0,23,-25,?_,by decide,by decide⟩
    change addField (finalRoom true m).1.2 (refPacket true) = _
    rw [(pairValue m).2]
    exact addAxis true 24 (-24) (-1) (-1)

theorem blindMix (C : NNReal) (hc : 1 ≤ C) (b : Bool) (s : Room) :
    ¬ InClassQO C gTwo (put relayLink (combine (refPacket b) (small b s)))
      ⟨gTwo,leg (!b)⟩ := by
  have e := everyNonzero C hc _ 0 0 0 0 (emptyMix b s)
  cases b
  · exact fun a => (e.2.2.mp a) rfl
  · exact fun a => (by decide : ¬ ((0:ℤ) ≠ 0 ∨ (0:ℤ) ≠ 0)) (e.1.mp a)

theorem seesMix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (m : Memory) :
    let s := combine (refPacket b) (finalRoom b m)
    let t := cutQ relayLink (enter (!b) s)
    let w := leg (!b)
    Executes stepQO w (put relayLink s) (put relayLink (leave (!b) s)) ∧
    InClassQO C gTwo (put relayLink s) ⟨gTwo,w⟩ ∧
    WriterBoundary.ServesAt C hr t (act (writer site) t) ∧
    met C hr hq (put relayLink (leave (!b) s)) ∧
    charge w = keys ∧ calibration gTwo (charge w) = 3 := by
  have ok : permit (!b) b := by cases b <;> simp [permit]
  obtain ⟨run,srv,done⟩ := runOne C hc hr hq (actualMix b m) (!b) ok
  refine ⟨run,(gates C hc (actualMix b m) (!b)).1.mpr ok,srv,done,Reuse.price _,?_⟩
  rw [Reuse.price]
  exact ServingMotion.exact_bill site

theorem noInternalAddition (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo) :
    let s := finalRoom b m
    let t := small b s
    ¬ (Executes stepQO w (put relayLink s) (put relayLink (combine (refPacket b) s)) ∧
       Executes stepQO w (put relayLink t) (put relayLink (combine (refPacket b) t))) := by
  intro s t both
  have e : ∀ C, InClassQO C gTwo (put relayLink s) = InClassQO C gTwo (put relayLink t) :=
    fun C => representative (atEnd m b) flat relayLink C
  have eq := afterCommon w e both.1 both.2 1
  have yes := (gates 1 le_rfl (actualMix b m) (!b)).1.mpr (by cases b <;> simp [permit])
  exact blindMix 1 le_rfl b s ((congrFun eq ⟨gTwo,leg (!b)⟩).mp yes)

end Seeker.LinkedScale
