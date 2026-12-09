import X42Serve
import X42Short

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)
def both42 (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (x y : Room) (A B : Joint2) :=
  ((separates42 C (seat T x) (seat T y) ↔ break42 A B) ∧
    (break42 A B ↔ serviced42 C hr hq x y)) ∧
  ((separates42 C (seat T y) (seat T x) ↔ break42 B A) ∧
    (break42 B A ↔ serviced42 C hr hq y x))

theorem bothWays42 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (x y : Room) {A B : Joint2} (m : memoryEq (seat T x) (seat T y))
    (a : x.1.2 = onlyAtJ site site A) (b : y.1.2 = onlyAtJ site site B)
    (la : live42 A) (lb : live42 B) : both42 C hr hq x y A B :=
  ⟨criterion42 C hc hr hq x y m a b la lb,
   criterion42 C hc hr hq y x ⟨m.1.symm,m.2.symm⟩ b a lb la⟩

theorem twoStages42 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    both42 C hr hq (stage m true 2) (negStage m 2) positive negative ∧
    both42 C hr hq (end41 (stage m true 2)) (end41 (negStage m 2)) resultP resultN := by
  intro hr hq
  obtain ⟨task,fam,_,pos,neg,_,_,late,_⟩ := compare41 C hc m
  obtain ⟨_,_,_,_,_,_,_,early,_⟩ := bothSigns C hc m 1
  have p : (stage m true 2).1.2 = onlyAtJ site site positive := by
    rw [keptGrid,second39]; rfl
  have q : (negStage m 2).1.2 = onlyAtJ site site negative := by
    rw [negativeGrid,second39]; rfl
  exact ⟨task,fam,bothWays42 C hc hr hq _ _ early p q ⟨rfl,by decide⟩ ⟨rfl,by decide⟩,
    bothWays42 C hc hr hq _ _ late pos.2.2.2 neg.2.2.2
      ⟨rfl,contrast41.2.2.1⟩ ⟨rfl,contrast41.2.2.2⟩⟩

theorem whole42 (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    (gap : break42 resultP resultN) :
    ∃ u : Word Fr gTwo gTwo,
      let w := long41.append (u.append (writeServe site))
      charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
      InClassQO C gTwo (loadAt T T true m) ⟨gTwo,w⟩ ∧
      ¬ InClassQO C gTwo (seat T (control39 m)) ⟨gTwo,w⟩ := by
  obtain ⟨_,_,_,pos,neg,_,_,_,_⟩ := compare41 C hc m
  obtain ⟨u,_,_,bill,_,_,_,_,_,_,yes,no⟩ := (twoStages42 C hc m).2.2.2.1.2.mp gap
  refine ⟨u,?_⟩
  intro w
  have price : charge w = keys := by
    unfold w
    rw [charge_append,total41.1,bill,Finset.union_idempotent]
  refine ⟨price,by rw [price]; exact ServingMotion.exact_bill site,?_,?_⟩
  · obtain ⟨⟨z,go⟩,_⟩ := yes
    refine ⟨⟨z,(executes_append stepQO long41 _ _ _).mpr ⟨_,pos.1,go⟩⟩,?_⟩
    change calibration gTwo (charge w) ≤ _
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rintro ⟨⟨z,run⟩,_⟩
    obtain ⟨t,r,g⟩ := (executes_append stepQO long41 (u.append (writeServe site)) _ _).mp run
    have e := uniqueQ long41 r neg.1
    subst t
    apply no
    refine ⟨⟨_,g⟩,?_⟩
    change calibration gTwo (charge (u.append (writeServe site))) ≤ _
    rw [bill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Kernel042
