import V41Slice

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
namespace Seeker.Round041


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

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

def first3 : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.tick1 (1,0)))
    (.cons (.grid _ (.tick1 (2,0))) (.nil _)))
def path41 := (first3.append first3).append Coupling.motion
def pre41 (s : Room) : Room := shiftGrid s (twiceQ T (left6 s.1.2))
def end41 (s : Room) : Room := finishAt T (pre41 s)
def trial41 := path41.append Coupling.trial
def long41 := (Tube038.times 2).append trial41

theorem free41 : charge path41 = ∅ := by
  have f : charge first3 = ∅ := by
    simp [first3,charge,keptByFragments,keptFrag,TiedGrid.kf]
  rw [path41,charge_append,charge_append,f,Coupling.cost.1,Finset.union_empty,Finset.union_empty]

theorem total41 : charge long41 = keys ∧ calibration gTwo (charge long41) = 3 := by
  have a : charge long41 = keys := by
    rw [long41,charge_append,billT,trial41,charge_append,free41,Coupling.cost.2.1,
      Finset.empty_union,Finset.union_idempotent]
  exact ⟨a,by rw [a]; exact ServingMotion.exact_bill site⟩

theorem move41 (s : Room) :
    Executes stepQO path41 (seat T s) (seat T (pre41 s)) := by
  let midway (r : Room) := shiftGrid r (left3 r.1.2)
  have l (r : Room) : Executes stepQO first3 (seat T r) (seat T (midway r)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have r (v : Room) : Executes stepQO Coupling.motion (seat T v) (seat T (cutQ T v)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
     _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have q := (executes_append stepQO first3 first3 _ _).mpr ⟨_,l s,l (midway s)⟩
  exact (executes_append stepQO (first3.append first3) Coupling.motion _ _).mpr
    ⟨_,q,r (midway (midway s))⟩

def carried41 (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (x : StQ gTwo) (s : Room) (j : TwoWays.Joint2) : Prop :=
  Executes stepQO long41 x (seat T (end41 s)) ∧
  InClassQO C gTwo x ⟨gTwo,long41⟩ ∧ serveT C hr hq T (pre41 s) ∧
  (end41 s).1.2 = onlyAtJ site site j

theorem pathRun41 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (x : StQ gTwo) (s : Room) (j : TwoWays.Joint2)
    (early : Executes stepQO (Tube038.times 2) x (seat T s))
    (val : select41 s.1.2 = j) (nz : j ≠ zeroJ) : carried41 C hr hq x s j := by
  have e : proj T (pre41 s) = j := val
  have a := original C hc hr hq T (pre41 s) (by rw [e]; exact nz)
  have run : Executes stepQO long41 x (seat T (end41 s)) :=
    (executes_append stepQO (Tube038.times 2) trial41 _ _).mpr
      ⟨_,early,(executes_append stepQO path41 Coupling.trial _ _).mpr ⟨_,move41 s,a.1⟩⟩
  refine ⟨run,⟨⟨_,run⟩,?_⟩,a,?_⟩
  · change calibration gTwo (charge long41) ≤ _
    rw [total41.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · exact (finishData T (pre41 s)).1.trans (congrArg (onlyAtJ site site) e)

end Seeker.Round041
