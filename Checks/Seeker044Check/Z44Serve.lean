import Z44Track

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

open APFMark.Inside (knockFirst knockFirstWire)
def coupled44 : Fr gTwo gTwo := .knockBoth (0,0)
def service44 := Word.cons coupled44 Coupling.trial
def armed44 (b : Bool) (m : Memory) : Room :=
  ((fun _ => false,field (0,1) (source b)),knockFirst (knockSecond m))

theorem cost44 : charge service44 = keys ∧ calibration gTwo (charge service44) = 3 := by
  have k : keptFrag gTwo gTwo gTwo coupled44 ⊆ keys := by
    unfold coupled44
    rw [keptFrag,Finset.map_union]
    exact Finset.union_subset (Dispatch.wireCost knockFirstWire) (Dispatch.wireCost knockSecondWire)
  have price : charge service44 = keys := by
    change keptFrag gTwo gTwo gTwo coupled44 ∪ charge Coupling.trial = keys
    rw [Coupling.cost.2.1]
    exact Finset.union_eq_right.mpr k
  exact ⟨price,by rw [price]; exact ServingMotion.exact_bill site⟩

theorem arm44 (b : Bool) (m : Memory) :
    stepQO gTwo gTwo coupled44 (loadAt T T b m) (seat T (armed44 b m)) := by
  exact ⟨trivial,Prod.ext (Prod.ext (Prod.ext rfl (global41 (source b)).symm) rfl) rfl⟩

theorem out44 (b : Bool) (m : Memory) :
    proj T (armed44 b m) = joint (0,1) (proj T (start site b m)) := by
  change gainPair false (twiceQ T (field (0,1) (source b)) site site) =
    joint (0,1) (gainPair false (twiceQ T (source b) site site))
  simp only [twiceQ,passage,LinkedScale.second]
  have commute (j : TwoWays.Joint2) :
      gainPair false (joint (0,1) j) = joint (0,1) (gainPair false j) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [gainPair,joint,num,cmul]
  exact commute _

theorem task44 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge service44 = keys ∧ calibration gTwo (charge service44) = 3 ∧
    ∀ b, serveT C hr hq T (start site b m) ∧ serveT C hr hq T (armed44 b m) ∧
      Executes stepQO service44 (loadAt T T b m) (seat T (finishAt T (armed44 b m))) ∧
      InClassQO C gTwo (loadAt T T b m) ⟨gTwo,service44⟩ ∧
      (finishAt T (armed44 b m)).1.2 = onlyAtJ site site (joint (0,1) (outT b)) := by
  intro hr hq
  refine ⟨(exactTask C hr).1,(fixedFamily C hc hr hq m).2.1,cost44.1,cost44.2,?_⟩
  intro b
  have ok := (firstReady m b).1
  have u := original C hc hr hq T (start site b m) ok
  have v := original C hc hr hq T (armed44 b m) (by
    rw [out44]
    exact fun e => ok ((joint44 (0,1) (by decide) _).mp e))
  have run : Executes stepQO service44 (loadAt T T b m) (seat T (finishAt T (armed44 b m))) :=
    ⟨_,arm44 b m,v.1⟩
  refine ⟨u,v,run,⟨⟨_,run⟩,?_⟩,?_⟩
  · change calibration gTwo (charge service44) ≤ _
    rw [cost44.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [(finishData _ _).1,out44,firstT]

end Seeker.Split044
