import PairOrigin
import PairFuture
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

open APFOne.FirstPairRecord (rawJoint)

/-- Product A and a control with identical first factor. -/
def pairedSource (flip : Bool) :=
  TwoWays.pairOf ⟨1,0,-1,0⟩ (if flip then ⟨0,1,0,-1⟩ else ⟨1,0,1,0⟩)

def arm (flip : Bool) : JField := tickSecondThrough 1 (relayLink 1)
  (onlyAtJ site site (pairedSource flip))
def plusY : V3 := ⟨0,1,0⟩
def minusY : V3 := ⟨0,-1,0⟩

theorem matched :
    pairedSource false = rawJoint false ∧
    arm false site plusY = (⟨1,1,0,0⟩,⟨-1,-1,0,0⟩) ∧
    arm true site plusY = arm false site plusY ∧
    arm false site minusY = (⟨0,0,1,-1⟩,⟨0,0,-1,1⟩) ∧
    arm true site minusY = joint (-1,0) (arm false site minusY) ∧
    piece true (pairedSource true) = piece true (pairedSource false) ∧
    piece false (pairedSource true) = joint (-1,0) (piece false (pairedSource false)) :=
  by
    simp only [piece,pathLin,bases.1,bases.2.1,bases.2.2.1,bases.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controlUse (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (flip : Bool) (bs : List Bool) :
    let x := roomOf (pairedSource flip) m
    let w := plan (false :: bs)
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    Executes stepQO Coupling.trial (put relayLink x) (put relayLink (nextRoom x)) ∧
    met C hr hq (put relayLink (nextRoom x)) ∧
    (InClassQO C gTwo (put relayLink x) ⟨gTwo,w⟩ ↔ flip = false ∨ false ∉ bs) ∧
    (flip = false ∨ false ∉ bs → served C hr hq (false :: bs) x) := by
  have ok : opens (pairedSource flip) := by cases flip <;> unfold opens survives <;> decide
  have eq : survives (pairedSource flip) ↔ flip = false := by cases flip <;> unfold survives <;> decide
  obtain ⟨a,b,c,d⟩ := allUses C hc hr hq (pairedSource flip) m bs
  obtain ⟨go,_,_,done⟩ := Downstream.works C hc hr hq _ ((firstIff _ m).2 ok)
  rw [and_iff_right ok,eq] at c
  exact ⟨a,b,go,done,c,fun h => (d ok (h.imp_left eq.mpr)).2⟩

theorem originalUse (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (b : Bool) (bs : List Bool) :
    let w := plan (false :: bs)
    (InClassQO C gTwo (loadAt flat relayLink b m) ⟨gTwo,w⟩ ↔ b = false ∨ false ∉ bs) ∧
    (b = false ∨ false ∉ bs → served C hr hq (false :: bs) (start site b m)) := by
  have ok : opens (rawJoint b) := (firstIff _ m).1 (firstLive b m)
  have eq : survives (rawJoint b) ↔ b = false := by cases b <;> unfold survives <;> decide
  obtain ⟨_,_,c,d⟩ := allUses C hc hr hq (rawJoint b) m bs
  rw [and_iff_right ok,eq] at c
  exact ⟨c,fun h => (d ok (h.imp_left eq.mpr)).2⟩

end Seeker.PairedRead
