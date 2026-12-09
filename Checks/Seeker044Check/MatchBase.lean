import CoreClosure
import CoreDuty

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
namespace Seeker.ClosureTest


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
open Seeker.CoreTest


def alt : LinksQ := fun k p =>
  if (k = 1 ∧ p = site) ∨ (k = 2 ∧ p = (⟨1,0,-1⟩ : V3)) then 3 else 0

def proj (L : LinksQ) (s : Room) :=
  gainPair false (twiceQ L s.1.2 site site)
def finishAt (L : LinksQ) (s : Room) :=
  ServingMotion.finish (act (writer site) (cutQ L s))

theorem finishData (L : LinksQ) (s : Room) :
    (finishAt L s).1.2 = onlyAtJ site site (proj L s) ∧
    (finishAt L s).1.1 (pairKey site) = true := by
  refine ⟨rfl,?_⟩
  change Function.update s.1.1 (pairKey site) true (pairKey site) = true
  exact Function.update_self ..

theorem runAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (L : LinksQ) (s : Room) (ok : proj L s ≠ zeroJ) :
    Executes stepQO Coupling.trial (put L s) (put L (finishAt L s)) ∧
    InClassQO C gTwo (put L s) sameWord.val ∧
    WriterBoundary.ServesAt C hr (cutQ L s) (act (writer site) (cutQ L s)) ∧
    met C hr hq (put L (finishAt L s)) := by
  have kept := (finishData L s).2
  have srv := (FullLinkedService.service_iff C hc hr (cutQ L s)).mpr ok
  have go : Executes stepQO Coupling.trial (put L s) (put L (finishAt L s)) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,motionRun L s,_,⟨ok,rfl⟩,_,⟨kept,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,srv,resultTransfer C hr hq _ srv.2.2.2.2.2.1⟩
  change calibration gTwo (charge Coupling.trial) ≤ _
  rw [Coupling.cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem firstNecessary (L : LinksQ) (s : Room) {z : StQ gTwo}
    (go : Executes stepQO Coupling.trial (put L s) z) : proj L s ≠ zeroJ := by
  obtain ⟨u,pre,_,⟨ok,_⟩,_⟩ :=
    (executes_append stepQO motion (writeServe site) _ _).mp go
  have eq := uniqueQ _ pre (motionRun L s)
  subst u
  exact ok

theorem secondTest (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (L : LinksQ) (s : Room) (first : proj L s ≠ zeroJ) :
    InClassQO C gTwo (put L s) ⟨gTwo,twice⟩ ↔ proj L (finishAt L s) ≠ zeroJ := by
  have startRun := (runAt C hc hr hq L s first).1
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    obtain ⟨u,a,b⟩ := (executes_append stepQO Coupling.trial Coupling.trial _ _).mp go
    have eq := uniqueQ _ a startRun
    subst u
    exact firstNecessary _ _ b
  · intro ok
    have g := (runAt C hc hr hq L _ ok).1
    refine ⟨⟨_,(executes_append stepQO Coupling.trial Coupling.trial _ _).mpr
      ⟨_,startRun,g⟩⟩,?_⟩
    change calibration gTwo (charge twice) ≤ _
    rw [priceTwice.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.ClosureTest
