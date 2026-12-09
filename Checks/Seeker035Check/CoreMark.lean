import PairPhase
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
namespace Seeker.CoreTest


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

/-- In the unlinked model each physical dispatch, chosen from marks, respects the twin. -/
theorem dispatchMirror (x : Room) :
    Dispatch.direction (twin x) = Dispatch.direction x ∧
    Dispatch.beat (twin x) = twin (Dispatch.beat x) := by
  have run := (Dispatch.fires x (Dispatch.beat x) (Dispatch.code x)).mpr ⟨rfl,rfl⟩
  have eq := (Dispatch.fires _ _ _).mp (MarkPhase.replay _ (Dispatch.cost _) run)
  exact ⟨congrArg Dispatch.second eq.1.symm,eq.2.symm⟩

theorem allBeats (n : Nat) (x : Room) :
    Dispatch.beat^[n] (twin x) = twin (Dispatch.beat^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,(dispatchMirror _).2]

theorem anyMemory {g h : Ctx} (f : Fr g h) (x : St g) (e : keptFrag gTwo g h f ⊆ keys) :
    (runs f (twin x) ↔ runs f x) ∧ act f (twin x) = twin (act f x) :=
  MarkPhase.fragment f x e

theorem markAndKnock (x : Room) :
    shifted (twin x) = twin (shifted x) ∧
    turnField (M x.1.2) = M (turnField x.1.2) ∧
    fly (M x.1.2) = M (fly x.1.2) := by
  exact ⟨rfl,turnMirror _ _,secondLap _⟩

theorem linkedRestCounter (m : Memory) :
    let x := start site false m
    let a := listed.step () (twin x)
    let b := twin (listed.step () x)
    listed.out a = listed.out b ∧
    (a.1.2 site corner).1.r = 1 ∧ (b.1.2 site corner).1.r = -1 ∧ a ≠ b := by
  intro x a b
  have u : (a.1.2 site corner).1.r = 1 := by
    change ((advance (twin (start site false m))).1.2 site corner).1.r = _
    rw [twinStart]
    rfl
  have v : (b.1.2 site corner).1.r = -1 := by
    change (M (advance x).1.2 site corner).1.r = _
    rw [atZero]
    rfl
  refine ⟨byMemory a b rfl,u,v,?_⟩
  intro e
  rw [e,v] at u
  contradiction

theorem restNoControl (x y : Room) (e : x.1.2 = y.1.2) :
    (listed.step () x).1.2 = (listed.step () y).1.2 ∧
    (put relayLink (advance x)).1.2 = (put relayLink x).1.2 ∧
    charge three = ∅ :=
  ⟨congrArg (passage relayLink) e,fixedQuarterLinks _ (advanceRuns x),advanceFree⟩

end Seeker.CoreTest
