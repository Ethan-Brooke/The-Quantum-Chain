import PairPhase
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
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

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
def six : Meas :=
  ⟨[.tick 1,.tick 2,.tick 0,.tick 1,.tick 2,.tick 0],by
    intro u h p s
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp⟩

theorem home : site ∈ APFBridge.reach {site} six.val := by
  let step (k : Fin 3) (S : Finset V3) := S.image (MarkGrid.ahead k) ∪ S.image (MarkGrid.behind k)
  have f (k : Fin 3) {S : Finset V3} {x : V3} (h : x ∈ S) : MarkGrid.ahead k x ∈ step k S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)
  have g (k : Fin 3) {S : Finset V3} {x : V3} (h : x ∈ S) : MarkGrid.behind k x ∈ step k S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)
  exact g 0 (g 2 (g 1 (f 0 (f 2 (f 1 (Finset.mem_singleton_self site))))))

def outP : Out site six := (⟨site,home⟩,true)
def testVec (b : Bool) : Num4 := if b then ⟨1,0,-1,0⟩ else ⟨1,0,1,0⟩
def readP (L : LinksQ) (b : Bool) := reading L six.1 site outP.1.1 outP.2 (testVec b)

/-- The one-way reading is exactly the selected lower row's weight.
    No partial trace, extra detector or outcome address is inserted. -/
theorem lowerRow (L : LinksQ) (j : TwoWays.Joint2) :
    reading L six.1 site outP.1.1 outP.2 j.2 =
      TurnRule3.weight (gainPair false (twiceQ L (onlyAtJ site site j) site site)).2 := by
  have rowEq : (fun q => (onlyAtJ site site j site q).2) = MarkGrid.onlyAt site j.2 := by
    funext q
    by_cases e : q = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  change TurnRule3.weight (MarkWorld.partOn true (APFOne.Mirror.runThrough L six.1
    (MarkGrid.onlyAt site j.2) site)) = _
  rw [← rowEq]
  rfl

theorem scores :
    readP relayLink false = 32 ∧ readP relayLink true = 0 ∧
    readP flat false = 16 ∧ readP flat true = 16 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem actualRead (b : Bool) (m : Memory) :
    readP relayLink b = TurnRule3.weight ((released b m).1.2 site site).2 ∧
    readP flat b = TurnRule3.weight ((flatFinish m).1.2 site site).2 := by
  have field1 := heldField b m
  have field2 : (flatFinish m).1.2 = onlyAtJ site site (joint zeroGain TwoWays.singlet) := by
    change field zeroGain (onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  rw [field1,field2]
  cases b
  · rw [scores.1,scores.2.2.1]; exact ⟨rfl,rfl⟩
  · rw [scores.2.1,scores.2.2.2]; exact ⟨rfl,rfl⟩

theorem sibWitness :
    ∃ (m : Meas) (o : Out site m),
        reading relayLink m.1 site o.1.1 o.2 ⟨1,0,1,0⟩ ≠
        reading relayLink m.1 site o.1.1 o.2 ⟨1,0,-1,0⟩ := by
  refine ⟨six,outP,?_⟩
  change readP relayLink false ≠ readP relayLink true
  rw [scores.1,scores.2.1]
  decide

end Seeker.CoreTest
